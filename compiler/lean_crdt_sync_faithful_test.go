package compiler

import (
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// The failure frames of spec/lean/Oak/Stdlib/CrdtSyncLaws.lean are theorems
// about the Lean extraction of stdlib/crdt_sync.oak. This test ties that
// extraction to the compiled package for the anti-entropy layer, as
// TestLeanCrdtFaithful does for the rest of the package: the operations of
// a generated trace (the trace of TestE2EStdlibCrdtSync, forged messages
// included) are run from the state the model held before each one, by the
// compiled Oak code and by the extraction under the Lean interpreter, and
// every result, state and message byte must agree line for line. The Go
// model is only the source of the inputs here; that the package agrees with
// it is the differential test. Skipped without the Lean toolchain.
func TestLeanCrdtSyncFaithful(t *testing.T) {
	skipInShort(t)
	lake := findLake()
	if lake == "" {
		t.Skip("lake not found (PATH or ~/.elan/bin); the faithfulness check needs the Lean toolchain")
	}
	root, err := filepath.Abs(filepath.Join("..", "spec", "lean"))
	if err != nil {
		t.Fatal(err)
	}
	oak, lean, lines := crdtSyncFaithfulPrograms(t, rand.New(rand.NewSource(20261130)))
	if dump := os.Getenv("OAK_FAITHFUL_DUMP"); dump != "" {
		_ = os.MkdirAll(dump, 0o755)
		_ = os.WriteFile(filepath.Join(dump, "crdt_sync_main.oak"), []byte(oak), 0o644)
		_ = os.WriteFile(filepath.Join(dump, "crdt_sync_faithful.lean"), []byte(lean), 0o644)
	}
	stdout := crdtRun(t, "crdt_sync_faithful", oak)

	build := exec.Command(lake, "build", "Oak.Stdlib.CrdtExtracted")
	build.Dir = root
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("lake build: %v\n%s", err, out)
	}
	driver := filepath.Join(t.TempDir(), "crdt_sync_faithful.lean")
	if err := os.WriteFile(driver, []byte(lean), 0o644); err != nil {
		t.Fatal(err)
	}
	run := exec.Command(lake, "env", "lean", "--run", driver)
	run.Dir = root
	leanOut, err := run.CombinedOutput()
	if err != nil {
		t.Fatalf("lake env lean --run: %v\n%s", err, leanOut)
	}
	oakLines := strings.Split(strings.TrimRight(stdout, "\n"), "\n")
	leanLines := strings.Split(strings.TrimRight(string(leanOut), "\n"), "\n")
	if len(oakLines) != lines || len(leanLines) != lines {
		t.Fatalf("line counts: oak %d, lean %d, want %d\n--- lean\n%s", len(oakLines), len(leanLines), lines, tailLines(string(leanOut), 8))
	}
	for i := range oakLines {
		if oakLines[i] != leanLines[i] {
			t.Fatalf("line %d differs\n  oak:  %s\n  lean: %s", i+1, oakLines[i], leanLines[i])
		}
	}
	t.Logf("%d cases agree", lines)
}

const crdtSyncFaithfulOak = `
sync_fill: (dst: [*]crdt.Dotted, pairs: []u64, n: u32): () {
  i: u32 = 0
  while i < n {
    dst[i] = crdt.Dotted { key: pairs[i * u32(2)], dot: pairs[i * u32(2) + u32(1)] }
    i = i + u32(1)
  }
}

sync_fill_slots: (dst: [*]crdt.SyncSlot, triples: []u64, n: u32): () {
  i: u32 = 0
  while i < n {
    dst[i] = crdt.SyncSlot { seq: triples[i * u32(3)], key: triples[i * u32(3) + u32(1)], dot: triples[i * u32(3) + u32(2)] }
    i = i + u32(1)
  }
}

show_log: (log: crdt.SyncLog): () {
  emit(log.next)
  emit(log.base)
  emit(u64(log.slots))
}

show_state: (e: [*]crdt.Dotted, vv: [*]u64): () {
  i: u32 = 0
  while i < len(e) {
    emit(e[i].key)
    emit(e[i].dot)
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(vv) {
    emit(vv[i])
    i = i + u32(1)
  }
}

show_slots: (sl: [*]crdt.SyncSlot): () {
  i: u32 = 0
  while i < len(sl) {
    emit(sl[i].seq)
    emit(sl[i].key)
    emit(sl[i].dot)
    i = i + u32(1)
  }
}

show_bytes: (b: []u8): () {
  i: u32 = 0
  while i < len(b) {
    emit(u64(u32(b[i])))
    i = i + u32(1)
  }
}

run_sync_receive: (e: [*]crdt.Dotted, ep: []u64, n: u32, vv: [*]u64, sl: [*]crdt.SyncSlot, sp: []u64, ns: u32, next: u64, base: u64, actor: u32, seen: u64, src: []u8, ge: [*]crdt.Dotted, gv: [*]u64): () {
  sync_fill(e, ep, n)
  sync_fill_slots(sl, sp, ns)
  crdt.sync_receive(e, n, vv, sl, crdt.SyncLog { next: next, base: base, slots: ns }, actor, seen, src, ge, gv) ?
    | .Err(err) => { emit(err_code(err)) }
    | .Ok(r) => {
      emit(u64(0))
      emit(u64(r.count))
      show_log(r.log)
      emit(r.seen)
      emit(flag(r.refused))
    }
  show_state(e, vv)
  show_slots(sl)
  newline()
}

run_sync_record: (add: Bool, key: u64, actor: u32, e: [*]crdt.Dotted, ep: []u64, n: u32, vv: [*]u64, sl: [*]crdt.SyncSlot, sp: []u64, ns: u32, next: u64, base: u64): () {
  gone: [9]crdt.Dotted
  sync_fill(e, ep, n)
  sync_fill_slots(sl, sp, ns)
  res: Result[crdt.Delta, crdt.Error] = add ? crdt.awset_add_delta(e, n, vv, actor, key, span(&gone)) | crdt.awset_remove_delta(e, n, key, span(&gone))
  res ?
    | .Err(err) => { emit(err_code(err)) }
    | .Ok(d) => {
      emit(u64(0))
      emit(u64(d.count))
      emit(d.live.key)
      emit(d.live.dot)
      emit(flag(d.has_live))
      emit(u64(d.dead))
      crdt.sync_record(sl, crdt.SyncLog { next: next, base: base, slots: ns }, d, view(&gone)) ?
        | .Err(err) => { emit(err_code(err)) }
        | .Ok(log) => {
          emit(u64(0))
          show_log(log)
        }
    }
  show_state(e, vv)
  show_slots(sl)
  newline()
}

run_sync_collect: (sl: [*]crdt.SyncSlot, sp: []u64, ns: u32, next: u64, base: u64, acked: []u64): () {
  sync_fill_slots(sl, sp, ns)
  crdt.sync_collect(sl, crdt.SyncLog { next: next, base: base, slots: ns }, acked) ?
    | .Err(err) => { emit(err_code(err)) }
    | .Ok(log) => {
      emit(u64(0))
      show_log(log)
    }
  show_slots(sl)
  newline()
}

run_sync_echo: (lo: u64, hi: u64, before: u64, after: u64): () {
  mine: crdt.SyncEcho = crdt.sync_echo(crdt.SyncEcho { lo: lo, hi: hi }, crdt.sync_open(before), crdt.sync_open(after))
  emit(mine.lo)
  emit(mine.hi)
  newline()
}

run_sync_send: (dst: [*]u8, sl: []crdt.SyncSlot, next: u64, base: u64, to: u32, acked: u64, lo: u64, hi: u64, e: []crdt.Dotted, vv: []u64): () {
  crdt.sync_send(dst, sl, crdt.SyncLog { next: next, base: base, slots: len(sl) }, to, acked, crdt.SyncEcho { lo: lo, hi: hi }, e, vv) ?
    | .Err(err) => { emit(err_code(err)) }
    | .Ok(sent) => {
      emit(u64(0))
      emit(u64(sent.bytes))
      emit(sent.hi)
      emit(flag(sent.full))
    }
}

run_sync_ack: (next: u64, acked: u64, seen: u64, refused: Bool): () {
  buf: [16]u8
  n: u32 = 0
  crdt.sync_ack_encode(span(&buf), seen, refused) ?
    | .Err(err) => { emit(err_code(err)) }
    | .Ok(written) => {
      n = written
      emit(u64(0))
      emit(u64(written))
    }
  crdt.sync_ack(crdt.sync_open(next), acked, view(&buf)[u32(0):n]) ?
    | .Err(err) => { emit(err_code(err)) }
    | .Ok(a) => {
      emit(u64(0))
      emit(a.acked)
      emit(flag(a.refused))
    }
  show_bytes(view(&buf))
  newline()
}
`

const crdtSyncFaithfulLean = `
def ss (xs : Array SyncSlot) : String := String.join (xs.toList.map (fun s => hx s.seq ++ hx s.key ++ hx s.dot))
def bs (xs : Array UInt8) : String := String.join (xs.toList.map (fun b => hx b.toUInt64))
def blankSlots (n : Nat) : Array SyncSlot := Array.replicate n { seq := 0, key := 0, dot := 0 }
def padSlots (xs : Array SyncSlot) (n : Nat) : Array SyncSlot := xs ++ blankSlots (n - xs.size)
def logText (l : SyncLog) : String := hx l.next ++ hx l.base ++ h32 l.slots

def caseSyncReceive (cap lcap g : Nat) (e : Array Dotted) (vv : Array UInt64) (sl : Array SyncSlot)
    (next base : UInt64) (actor : UInt32) (seen : UInt64) (src : Array UInt8) : String := Id.run do
  let log : SyncLog := { next := next, base := base, slots := sl.size.toUInt32 }
  let some (got, e1, vv1, sl1, _, _) :=
    sync_receive (pad e cap) e.size.toUInt32 vv (padSlots sl lcap) log actor seen src (blank g) (zeros vv.size) fuel | return "none"
  let head := match got with
    | .Err err => hx (ec err)
    | .Ok r => hx 0 ++ h32 r.count ++ logText r.log ++ hx r.seen ++ hb r.refused
  return head ++ ds e1 ++ hxs vv1 ++ ss sl1

def recordTail (lcap : Nat) (sl : Array SyncSlot) (log : SyncLog) (d : Delta) (gone e1 : Array Dotted)
    (vv1 : Array UInt64) : String := Id.run do
  let some (logged, sl1) := sync_record (padSlots sl lcap) log d gone fuel | return "none"
  let tail := match logged with
    | .Err err => hx (ec err)
    | .Ok l => hx 0 ++ logText l
  return hx 0 ++ h32 d.count ++ hx d.live.key ++ hx d.live.dot ++ hb d.has_live ++ h32 d.dead ++ tail ++ ds e1 ++ hxs vv1 ++ ss sl1

def caseSyncAdd (cap lcap : Nat) (key : UInt64) (actor : UInt32) (e : Array Dotted) (vv : Array UInt64)
    (sl : Array SyncSlot) (next base : UInt64) : String := Id.run do
  let log : SyncLog := { next := next, base := base, slots := sl.size.toUInt32 }
  let some (res, e1, vv1, gone) := awset_add_delta (pad e cap) e.size.toUInt32 vv actor key (blank 9) fuel | return "none"
  match res with
  | .Err err => return hx (ec err) ++ ds e1 ++ hxs vv1 ++ ss (padSlots sl lcap)
  | .Ok d => return recordTail lcap sl log d gone e1 vv1

def caseSyncRemove (cap lcap : Nat) (key : UInt64) (e : Array Dotted) (vv : Array UInt64)
    (sl : Array SyncSlot) (next base : UInt64) : String := Id.run do
  let log : SyncLog := { next := next, base := base, slots := sl.size.toUInt32 }
  let some (res, e1, gone) := awset_remove_delta (pad e cap) e.size.toUInt32 key (blank 9) fuel | return "none"
  match res with
  | .Err err => return hx (ec err) ++ ds e1 ++ hxs vv ++ ss (padSlots sl lcap)
  | .Ok d => return recordTail lcap sl log d gone e1 vv

def caseSyncCollect (lcap : Nat) (sl : Array SyncSlot) (next base : UInt64) (acked : Array UInt64) : String := Id.run do
  let log : SyncLog := { next := next, base := base, slots := sl.size.toUInt32 }
  let some (res, sl1) := sync_collect (padSlots sl lcap) log acked fuel | return "none"
  let head := match res with
    | .Err err => hx (ec err)
    | .Ok l => hx 0 ++ logText l
  return head ++ ss sl1

def caseSyncEcho (lo hi before after : UInt64) : String := Id.run do
  let some mine := sync_echo { lo := lo, hi := hi } { next := before, base := before, slots := 0 }
    { next := after, base := after, slots := 0 } fuel | return "none"
  return hx mine.lo ++ hx mine.hi

def caseSyncSend (room width : Nat) (sl : Array SyncSlot) (next base : UInt64) (to : UInt32) (acked lo hi : UInt64)
    (e : Array Dotted) (vv : Array UInt64) : String := Id.run do
  let log : SyncLog := { next := next, base := base, slots := sl.size.toUInt32 }
  let some (sent, dst) := sync_send (Array.replicate room 0) sl log to acked { lo := lo, hi := hi } e vv fuel | return "none"
  let head := match sent with
    | .Err err => hx (ec err)
    | .Ok s => hx 0 ++ h32 s.bytes ++ hx s.hi ++ hb s.full
  return head ++ bs (dst ++ Array.replicate (width - room) 0)

def caseSyncAck (next acked seen : UInt64) (refused : Bool) : String := Id.run do
  let some (written, buf) := sync_ack_encode (Array.replicate 16 0) seen refused fuel | return "none"
  let (head, n) := match written with
    | .Err err => (hx (ec err), (0 : UInt32))
    | .Ok w => (hx 0 ++ h32 w, w)
  let some read := sync_ack { next := next, base := next, slots := 0 } acked (buf.extract 0 n.toNat) fuel | return "none"
  let tail := match read with
    | .Err err => hx (ec err)
    | .Ok a => hx 0 ++ hx a.acked ++ hb a.refused
  return head ++ tail ++ bs buf
`

// crdtSyncFaithfulPrograms replays a generated trace on the model and, for
// each operation of the layer, emits one case: the state the replica held
// before the operation, and the operation, as an Oak function and as a Lean
// expression that print the same line.
func crdtSyncFaithfulPrograms(t *testing.T, random *rand.Rand) (oak, lean string, lines int) {
	t.Helper()
	cfg := crdtSyncConfig{replicas: 3, capacity: 9, logCap: 6, wire: 96, scratch: 9, kind: 0}
	trace := crdtSyncTrace(t, "faithful", random, cfg, 260, 3, true)
	var o, calls strings.Builder
	var leanLines []string
	o.WriteString(crdtDriverPrelude)
	o.WriteString(crdtSyncFaithfulOak)
	words := func(xs []uint64) (decl string, n int) {
		if len(xs) == 0 {
			return "[1]u64{ 0 }", 0
		}
		parts := make([]string, len(xs))
		for i, x := range xs {
			parts[i] = fmt.Sprint(x)
		}
		return fmt.Sprintf("[%d]u64{ %s }", len(xs), strings.Join(parts, ", ")), len(xs)
	}
	bytesDecl := func(b []byte) string {
		if len(b) == 0 {
			return "[1]u8 = [1]u8{ 0 }"
		}
		parts := make([]string, len(b))
		for i, x := range b {
			parts[i] = fmt.Sprint(x)
		}
		return fmt.Sprintf("[%d]u8 = [%d]u8{ %s }", len(b), len(b), strings.Join(parts, ", "))
	}
	leanWords := func(xs []uint64) string {
		parts := make([]string, len(xs))
		for i, x := range xs {
			parts[i] = fmt.Sprint(x)
		}
		return "(#[" + strings.Join(parts, ", ") + "] : Array UInt64)"
	}
	leanBytes := func(b []byte) string {
		parts := make([]string, len(b))
		for i, x := range b {
			parts[i] = fmt.Sprint(x)
		}
		return "(#[" + strings.Join(parts, ", ") + "] : Array UInt8)"
	}
	leanBool := map[bool]string{false: "false", true: "true"}
	m := newCrdtSyncModel(cfg)
	m.inj = trace.inj
	for _, op := range trace.ops {
		p := m.reps[op.r]
		entries := p.sorted()
		var pairs, triples []uint64
		leanEntries := make([]string, len(entries))
		for i, e := range entries {
			pairs = append(pairs, e.key, e.dot)
			leanEntries[i] = fmt.Sprintf("{ key := %d, dot := %d }", e.key, e.dot)
		}
		var leanSlots []string
		slot := func(seq uint64, e crdtEntry) {
			triples = append(triples, seq, e.key, e.dot)
			leanSlots = append(leanSlots, fmt.Sprintf("{ seq := %d, key := %d, dot := %d }", seq, e.key, e.dot))
		}
		for _, rec := range p.recs {
			if rec.live != nil {
				slot(rec.seq|crdtSyncLive, *rec.live)
			}
			for _, e := range rec.dead {
				slot(rec.seq, e)
			}
		}
		ns := len(triples) / 3
		pairDecl, _ := words(pairs)
		tripleDecl, _ := words(triples)
		vvDecl, _ := words(p.vv)
		le := "(#[" + strings.Join(leanEntries, ", ") + "] : Array Dotted)"
		ls := "(#[" + strings.Join(leanSlots, ", ") + "] : Array SyncSlot)"
		state := fmt.Sprintf("  e: [%d]crdt.Dotted\n  ep: %s = %s\n  vv: %s = %s\n  sl: [%d]crdt.SyncSlot\n  sp: %s = %s\n",
			cfg.capacity, strings.SplitN(pairDecl, "{", 2)[0], pairDecl, strings.SplitN(vvDecl, "{", 2)[0], vvDecl, cfg.logCap, strings.SplitN(tripleDecl, "{", 2)[0], tripleDecl)
		begin := func() {
			fmt.Fprintf(&o, "case_%d: (): () {\n%s", lines, state)
			fmt.Fprintf(&calls, "  case_%d()\n", lines)
		}
		end := func(leanCase string) {
			o.WriteString("}\n")
			leanLines = append(leanLines, "  IO.println ("+leanCase+")\n")
			lines++
		}
		switch op.op {
		case 0, 1:
			begin()
			fmt.Fprintf(&o, "  run_sync_record(%v, u64(%d), u32(%d), span(&e), view(&ep), u32(%d), span(&vv), span(&sl), view(&sp), u32(%d), u64(%d), u64(%d))\n",
				op.op == 0, op.x, op.r, len(entries), ns, p.next, p.base)
			if op.op == 0 {
				end(fmt.Sprintf("caseSyncAdd %d %d %d %d %s %s %s %d %d", cfg.capacity, cfg.logCap, op.x, op.r, le, leanWords(p.vv), ls, p.next, p.base))
			} else {
				end(fmt.Sprintf("caseSyncRemove %d %d %d %s %s %s %d %d", cfg.capacity, cfg.logCap, op.x, le, leanWords(p.vv), ls, p.next, p.base))
			}
		case 5:
			from := op.y
			if from == crdtSyncAcked {
				from = p.acked[op.x&255]
			}
			room := int(op.x >> 8)
			begin()
			fmt.Fprintf(&o, "  dst: [%d]u8\n  sync_fill(span(&e), view(&ep), u32(%d))\n  sync_fill_slots(span(&sl), view(&sp), u32(%d))\n", cfg.wire, len(entries), ns)
			peer := int(op.x & 255)
			fmt.Fprintf(&o, "  run_sync_send(span(&dst)[u32(0):u32(%d)], view(&sl)[u32(0):u32(%d)], u64(%d), u64(%d), u32(%d), u64(%d), u64(%d), u64(%d), view(&e)[u32(0):u32(%d)], view(&vv))\n  show_bytes(view(&dst))\n  newline()\n",
				room, ns, p.next, p.base, peer, from, p.elo[peer], p.ehi[peer], len(entries))
			end(fmt.Sprintf("caseSyncSend %d %d %s %d %d %d %d %d %d %s %s", room, cfg.wire, ls, p.next, p.base, peer, from, p.elo[peer], p.ehi[peer], le, leanWords(p.vv)))
		case 6, 10:
			var wire []byte
			if op.op == 6 {
				wire = m.msgs[op.x]
			} else {
				wire = m.inj[op.x>>16 : op.x>>16+op.x&65535]
			}
			seen := p.seen[op.y]
			begin()
			fmt.Fprintf(&o, "  src: %s\n  ge: [%d]crdt.Dotted\n  gv: [%d]u64\n", bytesDecl(wire), cfg.scratch, cfg.replicas)
			fmt.Fprintf(&o, "  run_sync_receive(span(&e), view(&ep), u32(%d), span(&vv), span(&sl), view(&sp), u32(%d), u64(%d), u64(%d), u32(%d), u64(%d), view(&src)[u32(0):u32(%d)], span(&ge), span(&gv))\n",
				len(entries), ns, p.next, p.base, op.r, seen, len(wire))
			end(fmt.Sprintf("caseSyncReceive %d %d %d %s %s %s %d %d %d %d %s", cfg.capacity, cfg.logCap, cfg.scratch, le, leanWords(p.vv), ls, p.next, p.base, op.r, seen, leanBytes(wire)))
			// The sender's echo after a receive that numbered none, one or
			// two changes.
			after := p.next + uint64(random.Intn(3))
			fmt.Fprintf(&o, "case_%d: (): () {\n  run_sync_echo(u64(%d), u64(%d), u64(%d), u64(%d))\n", lines, p.elo[op.y], p.ehi[op.y], p.next, after)
			fmt.Fprintf(&calls, "  case_%d()\n", lines)
			end(fmt.Sprintf("caseSyncEcho %d %d %d %d", p.elo[op.y], p.ehi[op.y], p.next, after))
			// The acknowledgement of what the model is about to answer, read
			// back against an old counter.
			refused := random.Intn(4) == 0
			old := uint64(random.Intn(int(p.next) + 2))
			fmt.Fprintf(&o, "case_%d: (): () {\n  run_sync_ack(u64(%d), u64(%d), u64(%d), %v)\n", lines, p.next, old, seen, refused)
			fmt.Fprintf(&calls, "  case_%d()\n", lines)
			end(fmt.Sprintf("caseSyncAck %d %d %d %s", p.next, old, seen, leanBool[refused]))
		case 8:
			var acked []uint64
			for j, a := range p.acked {
				if j != int(op.r) {
					acked = append(acked, a)
				}
			}
			ackDecl, _ := words(acked)
			begin()
			fmt.Fprintf(&o, "  ak: %s = %s\n  run_sync_collect(span(&sl), view(&sp), u32(%d), u64(%d), u64(%d), view(&ak))\n", strings.SplitN(ackDecl, "{", 2)[0], ackDecl, ns, p.next, p.base)
			end(fmt.Sprintf("caseSyncCollect %d %s %d %d %s", cfg.logCap, ls, p.next, p.base, leanWords(acked)))
		}
		m.push(op)
	}
	var l, parts strings.Builder
	// The helpers of the package's faithfulness driver, without its cases.
	l.WriteString(crdtFaithfulLean[:strings.Index(crdtFaithfulLean, "\ndef mergeCases")])
	l.WriteString(crdtSyncFaithfulLean)
	for i := 0; i < len(leanLines); i += 16 {
		fmt.Fprintf(&l, "\ndef syncCases%d : IO Unit := do\n%s", i/16, strings.Join(leanLines[i:min(i+16, len(leanLines))], ""))
		fmt.Fprintf(&parts, "  syncCases%d\n", i/16)
	}
	l.WriteString("\ndef main : IO Unit := do\n" + parts.String())
	o.WriteString("main: (): i32 {\n")
	o.WriteString(calls.String())
	o.WriteString("  42\n}\n")
	return o.String(), l.String(), lines
}
