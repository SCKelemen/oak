package compiler

import (
	"bytes"
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// The capacity bounds of the rings (stdlib/rings.oak;
// docs/spec/65-machine-memory.md §1, "Ring capacity"). The SPSC ring admits
// one slot. The rings that hand a slot over through its sequence cell
// (MPSC and MPMC, by compare-exchange or by ticket) need two: with one
// slot the published sequence `pos + 1` is also the next round's
// enqueue-ready sequence `pos + capacity`, so `mpsc_push` and `mpmc_push`
// accepted a push into a full ring, the item was lost and the ring never
// delivered again (v1 review 2026-11, stdlib-core finding 1). Every such
// form now refuses a one-slot ring at its shape check.

// ringsOutcome is what one realization made of a rings program: the value
// of main, or the trap that stopped it with the message it left (the
// interpreter's error, the compiled program's standard error).
type ringsOutcome struct {
	value   int64
	trapped bool
	message string
}

// interpretRings evaluates the checked program and calls main, as
// interpretModule does, but returns a trap instead of failing the test.
func interpretRings(t *testing.T, program string) ringsOutcome {
	t.Helper()
	model, err := New().WithPackageDir(ringsModule(t, program)).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		t.Fatalf("interpreter error evaluating program: %s", e.Message)
	}
	result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env)
	switch r := result.(type) {
	case *object.Error:
		return ringsOutcome{trapped: true, message: r.Message}
	case *object.Integer:
		return ringsOutcome{value: r.Value}
	}
	t.Fatalf("main() returned %s", result.Inspect())
	return ringsOutcome{}
}

// runRings compiles the program through the C backend and runs it, keeping
// the standard error a failed assertion reports on.
func runRings(t *testing.T, program string) ringsOutcome {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	code, err := New().WithPackageDir(ringsModule(t, program)).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	dir := t.TempDir()
	cPath, binPath := filepath.Join(dir, "program.c"), filepath.Join(dir, "program")
	if err := os.WriteFile(cPath, []byte(code), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(cc, "-std=c99", "-O1", "-o", binPath, cPath).CombinedOutput(); err != nil {
		t.Fatalf("cc failed: %v\n%s", err, out)
	}
	ctx, cancel := context.WithTimeout(context.Background(), runDeadline)
	defer cancel()
	run := exec.CommandContext(ctx, binPath)
	var stderr bytes.Buffer
	run.Stderr = &stderr
	err = run.Run()
	if ctx.Err() == context.DeadlineExceeded {
		t.Fatalf("compiled program did not finish within %s (a stuck ring):\n%s", runDeadline, stderr.String())
	}
	if err == nil {
		return ringsOutcome{message: stderr.String()}
	}
	var exitErr *exec.ExitError
	if errors.As(err, &exitErr) {
		if exitErr.ExitCode() < 0 {
			return ringsOutcome{trapped: true, message: stderr.String()}
		}
		return ringsOutcome{value: int64(exitErr.ExitCode()), message: stderr.String()}
	}
	t.Fatalf("run failed: %v", err)
	return ringsOutcome{}
}

// requireRingsRefused requires both realizations to stop the program at a
// failed assertion, the compiled one inside the rings package.
func requireRingsRefused(t *testing.T, program string) {
	t.Helper()
	if got := interpretRings(t, program); !got.trapped || !strings.Contains(got.message, "assertion failed") {
		t.Errorf("interpreter: value %d trapped %v (%q), want a failed assertion", got.value, got.trapped, got.message)
	}
	if got := runRings(t, program); !got.trapped || !strings.Contains(got.message, "oak: assertion failed at <stdlib>/rings.oak") {
		t.Errorf("compiled: exit %d trapped %v (%q), want a failed assertion in rings.oak", got.value, got.trapped, got.message)
	}
}

// requireRingsValue requires both realizations to finish with main's value.
func requireRingsValue(t *testing.T, program string, want int64) {
	t.Helper()
	if got := interpretRings(t, program); got.trapped || got.value != want {
		t.Errorf("interpreter: value %d trapped %v (%q), want %d", got.value, got.trapped, got.message, want)
	}
	if got := runRings(t, program); got.trapped || got.value != want {
		t.Errorf("compiled: exit %d trapped %v (%q), want %d", got.value, got.trapped, got.message, want)
	}
}

// The program of the finding, unchanged. Its exit code encodes
// 100*first + 10*second + popped + 20*third + again: a ring of one slot
// that worked would give 132; before the bound the second and third pushes
// reported success, both pops returned None and it exited 130. A one-slot
// MPSC ring is now refused before any push.
const ringsOneSlotFindingProgram = `package main

import(std)
import("rings")

main: (): i32 {
  state: [1]rings.MpscCursor
  seqs: [1]rings.SeqCell
  data: [1]u32
  cursor: [*]rings.MpscCursor = span(&state)
  cells: [*]rings.SeqCell = span(&seqs)
  storage: [*]u32 = span(&data)
  rings.mpsc_init(cursor, cells)
  first: Bool = rings.mpsc_push[u32](cursor, cells, storage, u32(7))
  second: Bool = rings.mpsc_push[u32](cursor, cells, storage, u32(9))
  popped: u32 = rings.mpsc_pop[u32](cursor, cells, storage) ? | .Some(v) => v | .None => u32(0)
  third: Bool = rings.mpsc_push[u32](cursor, cells, storage, u32(5))
  again: u32 = rings.mpsc_pop[u32](cursor, cells, storage) ? | .Some(v) => v | .None => u32(0)
  code: u32 = (first ? u32(100) | u32(0)) + (second ? u32(10) | u32(0)) + popped + (third ? u32(20) | u32(0)) + again
  i32_bits_u32(code)
}
`

func TestE2ERingsOneSlotFinding(t *testing.T) {
	requireRingsRefused(t, ringsOneSlotFindingProgram)
}

// ringsOneCallProgram is one call of a sequence-cell form on a ring of the
// given capacity, zero-initialized: for position 0 that is the state the
// init functions leave, so the call is reached with a well-formed ring and
// no earlier check in its way.
func ringsOneCallProgram(kind, capacity string, cursor, storage bool, body string) string {
	var b strings.Builder
	b.WriteString("package main\n\nimport(std)\nimport(\"rings\")\n\nmain: (): i32 {\n")
	if cursor {
		b.WriteString("  state: [1]rings." + kind + "Cursor\n")
	}
	b.WriteString("  cells: [" + capacity + "]rings.SeqCell\n")
	if storage {
		b.WriteString("  data: [" + capacity + "]u32\n")
	}
	if cursor {
		b.WriteString("  cursor: [*]rings." + kind + "Cursor = span(&state)\n")
	}
	b.WriteString("  seqs: [*]rings.SeqCell = span(&cells)\n")
	if storage {
		b.WriteString("  storage: [*]u32 = span(&data)\n")
	}
	b.WriteString(body + "}\n")
	return b.String()
}

// Every form that reads or writes a sequence cell refuses a one-slot ring
// by itself: the two init functions, the compare-exchange push and pop of
// both rings, and the ticket publish and take, which take no cursor and
// state the shape themselves. The same call on two slots returns 42, so
// the capacity is what is refused.
func TestE2ERingsCapacityOneRefused(t *testing.T) {
	accepted := "  code: i32 = ok ? i32(42) | i32(1)\n  code\n"
	forms := []struct {
		name, kind      string
		cursor, storage bool
		body            string
	}{
		{"mpsc_init", "Mpsc", true, false, "  rings.mpsc_init(cursor, seqs)\n  i32(42)\n"},
		{"mpsc_push", "Mpsc", true, true, "  ok: Bool = rings.mpsc_push[u32](cursor, seqs, storage, u32(7))\n" + accepted},
		{"mpsc_pop", "Mpsc", true, true, "  i32_bits_u32(option_or[u32](rings.mpsc_pop[u32](cursor, seqs, storage), u32(42)))\n"},
		{"mpsc_publish", "Mpsc", false, true, "  ok: Bool = rings.mpsc_publish[u32](seqs, storage, u32(0), u32(7))\n" + accepted},
		{"mpmc_init", "Mpmc", true, false, "  rings.mpmc_init(cursor, seqs)\n  i32(42)\n"},
		{"mpmc_push", "Mpmc", true, true, "  ok: Bool = rings.mpmc_push[u32](cursor, seqs, storage, u32(7))\n" + accepted},
		{"mpmc_pop", "Mpmc", true, true, "  i32_bits_u32(option_or[u32](rings.mpmc_pop[u32](cursor, seqs, storage), u32(42)))\n"},
		{"mpmc_publish", "Mpmc", false, true, "  ok: Bool = rings.mpmc_publish[u32](seqs, storage, u32(0), u32(7))\n" + accepted},
		{"mpmc_take", "Mpmc", false, true, "  i32_bits_u32(option_or[u32](rings.mpmc_take[u32](seqs, storage, u32(0)), u32(42)))\n"},
	}
	for _, form := range forms {
		t.Run(form.name, func(t *testing.T) {
			requireRingsRefused(t, ringsOneCallProgram(form.kind, "1", form.cursor, form.storage, form.body))
			requireRingsValue(t, ringsOneCallProgram(form.kind, "2", form.cursor, form.storage, form.body), 42)
		})
	}
}

// ringsMpscAt and ringsMpmcAt place an initialized ring at position base:
// every slot enqueue-ready for its position in [base, base + capacity),
// the state that base pushes and pops leave behind.
const ringsMpscAt = `
mpsc_at: (cursor: [*]rings.MpscCursor, seqs: [*]rings.SeqCell, base: u32): () {
  rings.mpsc_init(cursor, seqs)
  capacity: u32 = len(seqs)
  k: u32 = u32(0)
  while k < capacity {
    atomic_store_relaxed(seqs[(base + k) & (capacity - u32(1))].seq, base + k)
    k = k + u32(1)
  }
  atomic_store_relaxed(cursor[0].tail, base)
  cursor[0].head = base
}
`

const ringsMpmcAt = `
mpmc_at: (cursor: [*]rings.MpmcCursor, seqs: [*]rings.SeqCell, base: u32): () {
  rings.mpmc_init(cursor, seqs)
  capacity: u32 = len(seqs)
  k: u32 = u32(0)
  while k < capacity {
    atomic_store_relaxed(seqs[(base + k) & (capacity - u32(1))].seq, base + k)
    k = k + u32(1)
  }
  atomic_store_relaxed(cursor[0].tail, base)
  atomic_store_relaxed(cursor[0].head, base)
}
`

// ringsScenarioMain runs a scenario from position 0 and from 2^32 - 3, so
// the u32 positions wrap inside the second run. ringsScenarioFromZeroMain
// runs it from position 0 only.
const ringsScenarioMain = `
main: (): i32 {
  scenario(u32(0))
  scenario(u32(4294967293))
  i32(42)
}
`

const ringsScenarioFromZeroMain = `
main: (): i32 {
  scenario(u32(0))
  i32(42)
}
`

// The compare-exchange MPSC ring: CAPACITY pushes fill it, the next is
// refused, items leave in order, and after each take exactly one more fits.
const ringsMpscScenario = `package main

import(std)
import("rings")
` + ringsMpscAt + `
scenario: (base: u32): () {
  state: [1]rings.MpscCursor
  cells: [CAPACITY]rings.SeqCell
  data: [CAPACITY]u32
  cursor: [*]rings.MpscCursor = span(&state)
  seqs: [*]rings.SeqCell = span(&cells)
  storage: [*]u32 = span(&data)
  capacity: u32 = len(storage)
  mpsc_at(cursor, seqs, base)
  next_in: u32 = u32(100)
  next_out: u32 = u32(100)
  k: u32 = u32(0)
  while k < capacity {
    assert(rings.mpsc_push[u32](cursor, seqs, storage, next_in))
    next_in = next_in + u32(1)
    k = k + u32(1)
  }
  // a full ring refuses a push
  assert(!rings.mpsc_push[u32](cursor, seqs, storage, u32(9999)))
  round: u32 = u32(0)
  while round < u32(16) {
    assert(option_or[u32](rings.mpsc_pop[u32](cursor, seqs, storage), u32(0)) == next_out)
    next_out = next_out + u32(1)
    // full again after a take: exactly one more item fits
    assert(rings.mpsc_push[u32](cursor, seqs, storage, next_in))
    next_in = next_in + u32(1)
    assert(!rings.mpsc_push[u32](cursor, seqs, storage, u32(9999)))
    round = round + u32(1)
  }
  k = u32(0)
  while k < capacity {
    assert(option_or[u32](rings.mpsc_pop[u32](cursor, seqs, storage), u32(0)) == next_out)
    next_out = next_out + u32(1)
    k = k + u32(1)
  }
  assert(option_or[u32](rings.mpsc_pop[u32](cursor, seqs, storage), u32(7)) == u32(7))
  assert(atomic_load_relaxed(cursor[0].tail) == base + capacity + u32(16))
}
`

// The compare-exchange MPMC ring: the same scenario with consumers
// claiming on head.
const ringsMpmcScenario = `package main

import(std)
import("rings")
` + ringsMpmcAt + `
scenario: (base: u32): () {
  state: [1]rings.MpmcCursor
  cells: [CAPACITY]rings.SeqCell
  data: [CAPACITY]u32
  cursor: [*]rings.MpmcCursor = span(&state)
  seqs: [*]rings.SeqCell = span(&cells)
  storage: [*]u32 = span(&data)
  capacity: u32 = len(storage)
  mpmc_at(cursor, seqs, base)
  next_in: u32 = u32(100)
  next_out: u32 = u32(100)
  k: u32 = u32(0)
  while k < capacity {
    assert(rings.mpmc_push[u32](cursor, seqs, storage, next_in))
    next_in = next_in + u32(1)
    k = k + u32(1)
  }
  // a full ring refuses a push
  assert(!rings.mpmc_push[u32](cursor, seqs, storage, u32(9999)))
  round: u32 = u32(0)
  while round < u32(16) {
    assert(option_or[u32](rings.mpmc_pop[u32](cursor, seqs, storage), u32(0)) == next_out)
    next_out = next_out + u32(1)
    // full again after a take: exactly one more item fits
    assert(rings.mpmc_push[u32](cursor, seqs, storage, next_in))
    next_in = next_in + u32(1)
    assert(!rings.mpmc_push[u32](cursor, seqs, storage, u32(9999)))
    round = round + u32(1)
  }
  k = u32(0)
  while k < capacity {
    assert(option_or[u32](rings.mpmc_pop[u32](cursor, seqs, storage), u32(0)) == next_out)
    next_out = next_out + u32(1)
    k = k + u32(1)
  }
  assert(option_or[u32](rings.mpmc_pop[u32](cursor, seqs, storage), u32(7)) == u32(7))
  assert(atomic_load_relaxed(cursor[0].tail) == base + capacity + u32(16))
  assert(atomic_load_relaxed(cursor[0].head) == base + capacity + u32(16))
}
`

// Tickets on the MPSC ring: CAPACITY + 1 claims, the last sharing the
// first one's slot. Its publish waits while that slot is claimed for the
// first ticket and while it holds the first ticket's item, and succeeds
// once the consumer has recycled the slot.
const ringsMpscTicketScenario = `package main

import(std)
import("rings")
` + ringsMpscAt + `
scenario: (base: u32): () {
  state: [1]rings.MpscCursor
  cells: [CAPACITY]rings.SeqCell
  data: [CAPACITY]u32
  cursor: [*]rings.MpscCursor = span(&state)
  seqs: [*]rings.SeqCell = span(&cells)
  storage: [*]u32 = span(&data)
  capacity: u32 = len(storage)
  mpsc_at(cursor, seqs, base)
  round: u32 = u32(0)
  while round < u32(8) {
    first: u32 = rings.mpsc_claim(cursor)
    k: u32 = u32(1)
    while k <= capacity {
      assert(rings.mpsc_claim(cursor) == first + k)
      k = k + u32(1)
    }
    extra: u32 = first + capacity
    // every ticket but the first publishes, last claimed first
    k = capacity - u32(1)
    while k >= u32(1) {
      assert(rings.mpsc_publish[u32](seqs, storage, first + k, u32(100) + k))
      k = k - u32(1)
    }
    // the consumer waits at the unpublished first ticket
    assert(option_or[u32](rings.mpsc_pop[u32](cursor, seqs, storage), u32(7)) == u32(7))
    assert(!rings.mpsc_publish[u32](seqs, storage, extra, u32(100) + capacity))
    assert(rings.mpsc_publish[u32](seqs, storage, first, u32(100)))
    // the slot holds the first ticket's item: the extra ticket still waits
    assert(!rings.mpsc_publish[u32](seqs, storage, extra, u32(100) + capacity))
    assert(option_or[u32](rings.mpsc_pop[u32](cursor, seqs, storage), u32(7)) == u32(100))
    // recycled by the take: now it fits
    assert(rings.mpsc_publish[u32](seqs, storage, extra, u32(100) + capacity))
    k = u32(1)
    while k <= capacity {
      assert(option_or[u32](rings.mpsc_pop[u32](cursor, seqs, storage), u32(7)) == u32(100) + k)
      k = k + u32(1)
    }
    assert(option_or[u32](rings.mpsc_pop[u32](cursor, seqs, storage), u32(7)) == u32(7))
    round = round + u32(1)
  }
}
`

// Tickets on both sides of the MPMC ring: the extra ticket neither
// publishes over the first ticket's item nor takes it, and a taken
// position is not handed out twice.
const ringsMpmcTicketScenario = `package main

import(std)
import("rings")
` + ringsMpmcAt + `
scenario: (base: u32): () {
  state: [1]rings.MpmcCursor
  cells: [CAPACITY]rings.SeqCell
  data: [CAPACITY]u32
  cursor: [*]rings.MpmcCursor = span(&state)
  seqs: [*]rings.SeqCell = span(&cells)
  storage: [*]u32 = span(&data)
  capacity: u32 = len(storage)
  mpmc_at(cursor, seqs, base)
  round: u32 = u32(0)
  while round < u32(8) {
    first: u32 = rings.mpmc_claim_push(cursor)
    k: u32 = u32(1)
    while k <= capacity {
      assert(rings.mpmc_claim_push(cursor) == first + k)
      k = k + u32(1)
    }
    k = u32(0)
    while k <= capacity {
      assert(rings.mpmc_claim_pop(cursor) == first + k)
      k = k + u32(1)
    }
    extra: u32 = first + capacity
    k = capacity - u32(1)
    while k >= u32(1) {
      assert(rings.mpmc_publish[u32](seqs, storage, first + k, u32(100) + k))
      k = k - u32(1)
    }
    // nothing is published at the first ticket: its take waits
    assert(option_or[u32](rings.mpmc_take[u32](seqs, storage, first), u32(7)) == u32(7))
    assert(!rings.mpmc_publish[u32](seqs, storage, extra, u32(100) + capacity))
    assert(rings.mpmc_publish[u32](seqs, storage, first, u32(100)))
    assert(!rings.mpmc_publish[u32](seqs, storage, extra, u32(100) + capacity))
    assert(option_or[u32](rings.mpmc_take[u32](seqs, storage, extra), u32(7)) == u32(7))
    assert(option_or[u32](rings.mpmc_take[u32](seqs, storage, first), u32(7)) == u32(100))
    assert(option_or[u32](rings.mpmc_take[u32](seqs, storage, first), u32(7)) == u32(7))
    assert(rings.mpmc_publish[u32](seqs, storage, extra, u32(100) + capacity))
    k = u32(1)
    while k <= capacity {
      assert(option_or[u32](rings.mpmc_take[u32](seqs, storage, first + k), u32(7)) == u32(100) + k)
      k = k + u32(1)
    }
    round = round + u32(1)
  }
}
`

// The SPSC ring, every form: the scalar push and pop, the count, the
// zero-copy run and consume, and a reservation of the whole ring staged
// and then published by one commit.
const ringsSpscScenario = `package main

import(std)
import("rings")

scenario: (base: u32): () {
  state: [1]rings.SpscCursor
  batch_state: [1]rings.SpscProducerBatch
  data: [CAPACITY]u32
  input: [CAPACITY]u32
  cursor: [*]rings.SpscCursor = span(&state)
  batch: [*]rings.SpscProducerBatch = span(&batch_state)
  capacity: u32 = u32(CAPACITY)
  // Offline placement at position base: no endpoint is published to a thread.
  atomic_store_relaxed(cursor[0].head, base)
  atomic_store_relaxed(cursor[0].tail, base)
  cursor[0].head_seen = base
  cursor[0].tail_seen = base
  next_in: u32 = u32(100)
  next_out: u32 = u32(100)
  k: u32 = u32(0)
  while k < capacity {
    assert(rings.spsc_push[u32](cursor, span(&data), next_in))
    next_in = next_in + u32(1)
    input[k] = u32(200) + k
    k = k + u32(1)
  }
  // a full ring refuses a push and a reservation
  assert(!rings.spsc_push[u32](cursor, span(&data), u32(9999)))
  assert(!rings.spsc_reserve(cursor, batch, capacity, u32(1)))
  assert(rings.spsc_count(cursor) == capacity)
  round: u32 = u32(0)
  while round < u32(16) {
    assert(option_or[u32](rings.spsc_pop[u32](cursor, span(&data)), u32(0)) == next_out)
    next_out = next_out + u32(1)
    // full again after a take: exactly one more item fits
    assert(rings.spsc_push[u32](cursor, span(&data), next_in))
    next_in = next_in + u32(1)
    assert(!rings.spsc_push[u32](cursor, span(&data), u32(9999)))
    assert(rings.spsc_count(cursor) == capacity)
    round = round + u32(1)
  }
  // drain through the zero-copy runs
  drained: u32 = u32(0)
  while drained < capacity {
    seen: u32 = u32(0)
    {
      visible: []u32 = rings.spsc_run[u32](cursor, view(&data))
      assert(len(visible) >= u32(1))
      j: u32 = u32(0)
      while j < len(visible) {
        assert(visible[j] == next_out)
        next_out = next_out + u32(1)
        j = j + u32(1)
      }
      seen = len(visible)
    }
    assert(!rings.spsc_consume[u32](cursor, span(&data), capacity + u32(1)))
    assert(rings.spsc_consume[u32](cursor, span(&data), seen))
    drained = drained + seen
  }
  assert(option_or[u32](rings.spsc_pop[u32](cursor, span(&data)), u32(7)) == u32(7))
  assert(rings.spsc_count(cursor) == u32(0))
  // the whole ring reserved, staged, and published at once
  assert(!rings.spsc_reserve(cursor, batch, capacity, capacity + u32(1)))
  assert(rings.spsc_reserve(cursor, batch, capacity, capacity))
  assert(rings.spsc_put_run[u32](cursor, batch, span(&data), view(&input)) == capacity)
  assert(rings.spsc_count(cursor) == u32(0))
  assert(option_or[u32](rings.spsc_pop[u32](cursor, span(&data)), u32(7)) == u32(7))
  assert(rings.spsc_commit(cursor, batch, capacity))
  assert(!rings.spsc_reserve(cursor, batch, capacity, u32(1)))
  assert(!rings.spsc_push[u32](cursor, span(&data), u32(9999)))
  k = u32(0)
  while k < capacity {
    assert(option_or[u32](rings.spsc_pop[u32](cursor, span(&data)), u32(7)) == u32(200) + k)
    k = k + u32(1)
  }
  assert(rings.spsc_count(cursor) == u32(0))
}
`

// The smallest capacities each ring admits, in both realizations: one and
// two slots for the SPSC ring, two for every push, publish and take form
// of the rings with sequence cells. Each scenario fills the ring, is
// refused once more, takes one item and finds room for exactly one, from
// position 0 and across the wrap of the u32 positions.
//
// The ticket scenarios cross the wrap in the compiled program only. A
// ticket is an atomic fetch-add, and the interpreter computes it in 64
// bits without wrapping to the cell's width (evaluator/memory.go), so its
// claims past 2^32 - 1 are not the positions the compiled ring hands out.
// From position 0 the two realizations are compared as everywhere else.
func TestE2ERingsSmallCapacities(t *testing.T) {
	cases := []struct {
		name, scenario, capacity string
		tickets                  bool
	}{
		{"spsc one slot", ringsSpscScenario, "1", false},
		{"spsc two slots", ringsSpscScenario, "2", false},
		{"mpsc two slots", ringsMpscScenario, "2", false},
		{"mpmc two slots", ringsMpmcScenario, "2", false},
		{"mpsc tickets two slots", ringsMpscTicketScenario, "2", true},
		{"mpmc tickets two slots", ringsMpmcTicketScenario, "2", true},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			scenario := strings.ReplaceAll(c.scenario, "CAPACITY", c.capacity)
			interpreted := scenario + ringsScenarioMain
			if c.tickets {
				interpreted = scenario + ringsScenarioFromZeroMain
			}
			if got := interpretRings(t, interpreted); got.trapped || got.value != 42 {
				t.Errorf("interpreter: value %d trapped %v (%q), want 42", got.value, got.trapped, got.message)
			}
			if got := runRings(t, scenario+ringsScenarioMain); got.trapped || got.value != 42 {
				t.Errorf("compiled: exit %d trapped %v (%q), want 42", got.value, got.trapped, got.message)
			}
		})
	}
}
