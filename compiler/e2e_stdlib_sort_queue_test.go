package compiler

import (
	"cmp"
	"encoding/binary"
	"slices"
	"testing"
)

// The native test and the Lean extraction share this instantiation of sort.
// Queue IDs are tagged and each record carries a full-width ticket.
const stableQueueDriver = `
Queue: type = struct { }
QueueId[P]: type = struct { raw: u16 }
QueueEntry: type = struct { id: QueueId[Queue], ticket: u64 }
queue_order: (a: QueueEntry, b: QueueEntry): Ordering =
  a.id.raw < b.id.raw ? .Less | (a.id.raw == b.id.raw ? .Equal | .Greater)
sort_queue_entries: (items: [*]QueueEntry, scratch: [*]QueueEntry): Result[u32, sort.SortError] =
  sort.sort_stable_by(items, scratch, queue_order)
`

// Generate repeated IDs on both sides of each merge. Some distinct tickets
// share their low 56 bits. Zero and the maximum ticket also occur repeatedly.
const queueCaseData = `
queue_entry: (key: u16, ticket: u64): QueueEntry {
  id: QueueId[Queue]
  id.raw = key
  QueueEntry { id: id, ticket: ticket }
}
queue_ticket: (i: u32): u64 {
  selector: u32 = i % u32(7)
  selector == u32(0) ? u64(0) | (selector == u32(1) ? u64(0xffffffffffffffff) |
    ((u64(i % u32(256)) << u64(56)) | u64(0x00123456789abcde)))
}
`

func TestE2EStdlibSortStableByQueue(t *testing.T) {
	source := `package main
import("sort")
import("endian")
import("host")
` + stableQueueDriver + queueCaseData + `
queue_item: (i: u32): QueueEntry {
  keys: [5]u16 = [65535, 0, 32768, 32767, 1]
  queue_entry(keys[(i + i/u32(16)) % u32(5)], queue_ticket(i))
}
same_entry: (a: QueueEntry, b: QueueEntry): Bool = a.id.raw == b.id.raw && a.ticket == b.ticket
main: (): i32 {
  lengths: [12]u32 = [0, 1, 15, 16, 17, 31, 32, 33, 65, 127, 257, 513]
  rows: [515]QueueEntry
  scratch: [259]QueueEntry
  output: [5130]u8
  guard: QueueEntry = queue_entry(u16(99), u64(0xfedcba9876543210))
  batch: u32 = 0
  while batch < len(view(&lengths)) {
    n: u32 = lengths[batch]
    need: u32 = sort.sort_stable_scratch_len(n)
    mode: u32 = 0
    while mode < u32(3) {
      short: Bool = mode == u32(0) && need > u32(0)
      capacity: u32 = short ? need-u32(1) | (mode == u32(2) ? need+u32(1) | need)
      rows[0] = guard
      rows[n+u32(1)] = guard
      i: u32 = 0
      while i < n { rows[i+u32(1)] = queue_item(i); i = i+u32(1) }
      i = u32(0)
      while i < len(view(&scratch)) { scratch[i] = guard; i = i+u32(1) }
      result: Result[u32, sort.SortError] = sort_queue_entries(span(&rows)[1:n+u32(1)], span(&scratch)[1:capacity+u32(1)])
      assert(result ? | .Ok(k) => !short && k == n | .Err(e) => short && e == sort.SortError.ScratchTooSmall)
      assert(same_entry(rows[0], guard) && same_entry(rows[n+u32(1)], guard) && same_entry(scratch[0], guard))
      i = short ? u32(1) | need+u32(1)
      while i < len(view(&scratch)) { assert(same_entry(scratch[i], guard)); i = i+u32(1) }
      i = u32(0)
      while i < n {
        row: QueueEntry = rows[i+u32(1)]
        at: u32 = u32(10)*i
        assert(endian.write_u16_le(span(&output), at, row.id.raw) ? | .Ok(k) => k == u32(2) | _ => false)
        assert(endian.write_u64_le(span(&output), at+u32(2), row.ticket) ? | .Ok(k) => k == u32(8) | _ => false)
        i = i+u32(1)
      }
      assert(host.host_write_all(host.host_stdout(), view(&output)[0:n*u32(10)]))
      mode = mode+u32(1)
    }
    batch = batch+u32(1)
  }
  0
}`
	dir := writeModule(t, map[string]string{"oak.mod": "module example.com/queue\n", "main.oak": source})
	output, code, abnormal := buildAndRunFrom(t, "queue", New().WithPackageDir(dir))
	if abnormal || code != 0 {
		t.Fatalf("queue sort exited %d (abnormal %v)", code, abnormal)
	}
	data := []byte(output)
	type record struct {
		id     uint16
		ticket uint64
	}
	ids := [...]uint16{65535, 0, 32768, 32767, 1}
	for _, n := range []int{0, 1, 15, 16, 17, 31, 32, 33, 65, 127, 257, 513} {
		input := make([]record, n)
		for i := range input {
			ticket := uint64(i%256)<<56 | 0x00123456789abcde
			switch i % 7 {
			case 0:
				ticket = 0
			case 1:
				ticket = ^uint64(0)
			}
			input[i] = record{ids[(i+i/16)%len(ids)], ticket}
		}
		sorted := slices.Clone(input)
		slices.SortStableFunc(sorted, func(a, b record) int { return cmp.Compare(a.id, b.id) })
		for mode := range 3 {
			expected := sorted
			if mode == 0 && n > 16 {
				expected = input
			}
			for i, want := range expected {
				if len(data) < 10 {
					t.Fatalf("truncated output at length %d, mode %d, index %d", n, mode, i)
				}
				got := record{binary.LittleEndian.Uint16(data), binary.LittleEndian.Uint64(data[2:])}
				if got != want {
					t.Fatalf("length %d, mode %d, index %d: Oak %+v, Go %+v", n, mode, i, got, want)
				}
				data = data[10:]
			}
		}
	}
	if len(data) != 0 {
		t.Fatalf("%d unexpected trailing bytes", len(data))
	}
}
