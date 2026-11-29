package testrunner

import (
	"fmt"
	"strings"
	"testing"
)

// The conformance harness on an existing pair (docs/spec/110-testing.md,
// "Emulation"): `iosim`, the simulated realization of the IO port, against
// `ionative`, the operating system, in one program. A tape-drawn script of
// writes, reads, syncs and truncations on one file is applied to both
// through two small adapters that record each completion — the operation,
// its offset and length, and the result, the error and a checksum of the
// bytes read — in an `emulation.Log`; `check_conforms` requires the two
// logs to be equal call for call. Neither realization is changed.
const ioConformanceTest = `package main

import(std)
import("iosim")
import("ionative")
import(testing)
import("testing/property")
import("testing/emulation")

SIM_FAULTS: u32 = 0

// One step of the script: 0 write, 1 read, 2 fsync, 3 truncate.
Step: type = struct { op: u32, offset: u32, size: u32, fill: u8 }

// "oak_conform.bin" and a NUL at the start of the region.
path_into: (region: [*]u8): () {
  name: [16]u8 = [111, 97, 107, 95, 99, 111, 110, 102, 111, 114, 109, 46, 98, 105, 110, 0]
  i: u32 = u32(0)
  while i < u32(16) {
    region[i] = name[i]
    i = i + u32(1)
  }
}

checksum: (region: [*]u8, n: u32): u64 {
  sum: u64 = u64(14695981039346656037)
  i: u32 = u32(0)
  while i < n {
    sum = (sum ^ u64(region[u32(256) + i])) * u64(1099511628211)
    i = i + u32(1)
  }
  sum
}

fill: (region: [*]u8, step: Step): () {
  i: u32 = u32(0)
  while i < step.size {
    region[u32(256) + i] = step.fill + u8_trunc_u32(i)
    i = i + u32(1)
  }
}

sim_apply: (ring: [*]iosim.IoRing, requests: [*]iosim.IoRequest, completions: [*]iosim.IoCompletion, region: [*]u8, log: [*]emulation.Log[64], step: Step, tag: u64): () {
  step.op == u32(0) ? {
    fill(region, step)
    done: iosim.IoCompletion = iosim.io_pwrite_sync(ring, requests, completions, region, u32(0), u64(step.offset), iosim.io_buffer(u32(256), step.size), tag)
    recorded: u64 = emulation.record(log, step.op, u64(step.offset), u64(step.size), (u64(done.error) << u64(32)) | u64(done.result))
  }
  step.op == u32(1) ? {
    done: iosim.IoCompletion = iosim.io_pread_sync(ring, requests, completions, region, u32(0), u64(step.offset), iosim.io_buffer(u32(256), step.size), tag)
    recorded: u64 = emulation.record(log, step.op, u64(step.offset), u64(step.size), (u64(done.error) << u64(32)) | u64(done.result))
    summed: u64 = emulation.record(log, u32(9), u64(step.offset), u64(done.result), done.error == u32(0) ? checksum(region, done.result) | u64(0))
  }
  step.op == u32(2) ? {
    done: iosim.IoCompletion = iosim.io_fsync_sync(ring, requests, completions, region, u32(0), tag)
    recorded: u64 = emulation.record(log, step.op, u64(0), u64(0), (u64(done.error) << u64(32)) | u64(done.result))
  }
  step.op == u32(3) ? {
    assert(iosim.io_submit(ring, requests, iosim.io_request(iosim.io_op_truncate(), u32(0), u64(step.offset), u32(0), u32(0), tag, false)))
    assert(iosim.io_wait(ring, requests, completions, region, u32(1)) == u32(1))
    recorded: u64 = emulation.record(log, step.op, u64(step.offset), u64(0), u64(completions[0].error) << u64(32))
  }
}

native_apply: (ring: [*]ionative.IoRing, requests: [*]ionative.IoRequest, completions: [*]ionative.IoCompletion, region: [*]u8, log: [*]emulation.Log[64], step: Step, tag: u64): () {
  step.op == u32(0) ? {
    fill(region, step)
    done: ionative.IoCompletion = ionative.io_pwrite_sync(ring, requests, completions, region, u32(0), u64(step.offset), ionative.io_buffer(u32(256), step.size), tag)
    recorded: u64 = emulation.record(log, step.op, u64(step.offset), u64(step.size), (u64(done.error) << u64(32)) | u64(done.result))
  }
  step.op == u32(1) ? {
    done: ionative.IoCompletion = ionative.io_pread_sync(ring, requests, completions, region, u32(0), u64(step.offset), ionative.io_buffer(u32(256), step.size), tag)
    recorded: u64 = emulation.record(log, step.op, u64(step.offset), u64(step.size), (u64(done.error) << u64(32)) | u64(done.result))
    summed: u64 = emulation.record(log, u32(9), u64(step.offset), u64(done.result), done.error == u32(0) ? checksum(region, done.result) | u64(0))
  }
  step.op == u32(2) ? {
    done: ionative.IoCompletion = ionative.io_fsync_sync(ring, requests, completions, region, u32(0), tag)
    recorded: u64 = emulation.record(log, step.op, u64(0), u64(0), (u64(done.error) << u64(32)) | u64(done.result))
  }
  step.op == u32(3) ? {
    assert(ionative.io_submit(ring, requests, ionative.io_request(ionative.io_op_truncate(), u32(0), u64(step.offset), u32(0), u32(0), tag, false)))
    assert(ionative.io_wait(ring, requests, completions, region, u32(1)) == u32(1))
    recorded: u64 = emulation.record(log, step.op, u64(step.offset), u64(0), u64(completions[0].error) << u64(32))
  }
}

// 8540 the simulated and the native realization of the IO port answer the
// script alike.
PropertyIoSimConformsToNative: (data: []u8): () {
  tape: [1]TestChoices
  choices: [*]TestChoices = span(&tape)
  sim_ring: [1]iosim.IoRing
  sim_requests: [4]iosim.IoRequest
  sim_completions: [4]iosim.IoCompletion
  sim_region: [512]u8
  native_ring: [1]ionative.IoRing
  native_requests: [4]ionative.IoRequest
  native_completions: [4]ionative.IoCompletion
  native_region: [512]u8
  got: [1]emulation.Log[64]
  want: [1]emulation.Log[64]
  emulation.log_init(span(&got))
  emulation.log_init(span(&want))
  ones: [256]u8
  i: u32 = u32(0)
  while i < u32(256) {
    ones[i] = u8(255)
    i = i + u32(1)
  }
  iosim.io_attach(view(&ones), SIM_FAULTS)
  iosim.io_open_region(span(&sim_ring), span(&sim_region), u32(2))
  path_into(span(&sim_region))
  ionative.io_attach(data, u32(0))
  ionative.io_open_region(span(&native_ring), span(&native_region), u32(2))
  path_into(span(&native_region))
  // Start both from an absent file: remove any left by an earlier case,
  // then create it exclusively in slot 0.
  assert(ionative.io_submit(span(&native_ring), span(&native_requests), ionative.io_request(ionative.io_op_unlink(), u32(0), u64(0), u32(0), u32(16), u64(1), false)))
  assert(ionative.io_wait(span(&native_ring), span(&native_requests), span(&native_completions), span(&native_region), u32(1)) == u32(1))
  assert(ionative.io_submit(span(&native_ring), span(&native_requests), ionative.io_request(ionative.io_op_create(), u32(0), u64(0), u32(0), u32(16), u64(2), false)))
  assert(ionative.io_wait(span(&native_ring), span(&native_requests), span(&native_completions), span(&native_region), u32(1)) == u32(1))
  created: u64 = emulation.record(span(&want), u32(8), u64(0), u64(0), (u64(native_completions[0].error) << u64(32)) | u64(native_completions[0].result))
  assert(iosim.io_submit(span(&sim_ring), span(&sim_requests), iosim.io_request(iosim.io_op_create(), u32(0), u64(0), u32(0), u32(16), u64(2), false)))
  assert(iosim.io_wait(span(&sim_ring), span(&sim_requests), span(&sim_completions), span(&sim_region), u32(1)) == u32(1))
  made: u64 = emulation.record(span(&got), u32(8), u64(0), u64(0), (u64(sim_completions[0].error) << u64(32)) | u64(sim_completions[0].result))
  steps: u32 = property.range(choices, data, u32(1), u32(24))
  i = u32(0)
  while i < steps {
    step: Step = Step { op: property.range(choices, data, u32(0), u32(3)), offset: property.range(choices, data, u32(0), u32(300)), size: property.range(choices, data, u32(1), u32(200)), fill: test_byte(choices, data) }
    sim_apply(span(&sim_ring), span(&sim_requests), span(&sim_completions), span(&sim_region), span(&got), step, u64(i) + u64(10))
    native_apply(span(&native_ring), span(&native_requests), span(&native_completions), span(&native_region), span(&want), step, u64(i) + u64(10))
    i = i + u32(1)
  }
  emulation.check_conforms(span(&got), span(&want), u32(8540))
  testing_classify(emulation.count_of(span(&got), u32(1)) > u32(2) ? u32(1) | u32(0))
}
`

func ioConformanceFixture(t *testing.T, simFaults int) string {
	t.Helper()
	source := strings.Replace(ioConformanceTest, "SIM_FAULTS: u32 = 0", fmt.Sprintf("SIM_FAULTS: u32 = %d", simFaults), 1)
	return fixture(t, map[string]string{
		"oak.mod":          "module example.com/io_conformance\noak 0.1.0\n",
		"conform_test.oak": source,
	})
}

// The simulated IO realization conforms to the native one on generated
// scripts, and the harness fails when a divergence is planted in the
// emulator: with its dropped-write and bit-flip faults enabled over a tape
// that rolls them, the simulated file stops answering as the real one does.
func TestTestingEmulationIoConformance(t *testing.T) {
	// The native realization names its file in the working directory.
	t.Chdir(t.TempDir())
	dir := ioConformanceFixture(t, 0)
	code, results, stderr := runCLI(t, "--runs", "300", "--max-bytes", "512", dir)
	if code != 0 || len(results) != 1 || results[0].Status != "pass" {
		t.Fatalf("iosim does not conform to ionative: exit %d %+v %s", code, results, stderr)
	}
	planted := ioConformanceFixture(t, 4|16)
	code, results, stderr = runCLI(t, "--runs", "300", "--max-bytes", "512", planted)
	if code != 1 || len(results) != 1 || !strings.HasPrefix(results[0].Failure, "invariant:8540") {
		t.Fatalf("the planted divergence was not caught: exit %d %+v %s", code, results, stderr)
	}
	t.Logf("planted divergence caught at case %d: %v", results[0].Cases, results[0].Trace)
}
