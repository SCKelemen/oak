package compiler

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/target"
)

var coldEntrySystemEffects = []string{
	"msr daifset, #2", "msr hcr_el2", "msr vttbr_el2", "msr vtcr_el2", "msr cnthctl_el2",
	"msr cntvoff_el2", "msr sp_el1", "msr elr_el2", "msr spsr_el2", "isb",
}

// The hypervisor examples are proven as ordered sequences of system
// effects (docs/spec/94-assembler.md §8 "System effects"): the verdict is
// proof, names the events in order, and says what it does not prove. That
// proof is what lets the search select their cleaned-up bodies under
// opt.Search.RequireProven (the exact words are pinned in
// e2e_native_barrier_words_test.go).
func TestE2ENativeSystemEffectVerdicts(t *testing.T) {
	cases := []struct {
		name    string
		effects []string
	}{
		{"el2_cold_prepare", coldEntrySystemEffects},
		{"el2_cold_enter", append(slices.Clone(coldEntrySystemEffects), "eret")},
		{"stage2_vmalls12e1is_context_sync", []string{"dsb ish", "tlbi vmalls12e1is", "dsb ish", "isb"}},
		{"stage2_bbm_ordering_slice", []string{"dsb ish", "tlbi vmalls12e1is", "dsb ish"}},
	}
	tgt := target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64}
	for _, test := range cases {
		t.Run(test.name, func(t *testing.T) {
			path := filepath.Join("..", "examples", "hypervisor", test.name+".oak")
			source, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			model, joined, _ := nativeModelWithTarget(t, path, string(source), &tgt)
			verdict, present := model.NativeVerdicts[test.name]
			if !present || verdict.Kind != asm.VerdictProven {
				t.Fatalf("%s verdict = %s (%s), want proven\n%s", test.name, verdict.Kind, verdict.Message, joined)
			}
			if !slices.Equal(verdict.SystemEffects, test.effects) {
				t.Fatalf("%s system effects = %q, want %q", test.name, verdict.SystemEffects, test.effects)
			}
			for _, want := range []string{"proven as an ordered sequence of system effects", "what each instruction does, its encoding, and its register name are trusted"} {
				if !strings.Contains(verdict.Message, want) {
					t.Fatalf("%s verdict must say %q: %s", test.name, want, verdict.Message)
				}
			}
			if !strings.Contains(joined, "of the proven as ordered system effects") {
				t.Fatalf("the verdict totals must count the system-effect proofs apart:\n%s", joined)
			}
		})
	}
}

// A proof under the event model has a trusted part — what the
// instructions do — so the verified profile, which admits none, holds the
// body back under that reason.
func TestE2ENativeSystemEffectsOutsideVerifiedProfile(t *testing.T) {
	path := filepath.Join("..", "examples", "hypervisor", "el2_cold_prepare.oak")
	source, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	comp := New().WithSource(path, string(source)).
		WithTarget(target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64})
	if object, err := comp.EmitNativeObject(asm.ELF).Get(); err != nil || len(object) == 0 {
		t.Fatalf("ordinary native emission failed: %v", err)
	}
	object, err := comp.WithVerifiedProfile().EmitNativeObject(asm.ELF).Get()
	if err == nil || len(object) != 0 {
		t.Fatalf("verified profile emitted a body proven only as system effects: %d bytes, error %v", len(object), err)
	}
	for _, want := range []string{
		"verified profile: 1 bodies are not proven",
		"trusted: what its system instructions do (proven only as an ordered sequence of system effects) (1): el2_cold_prepare",
	} {
		if !strings.Contains(err.Error(), want) {
			t.Errorf("verified refusal lacks %q: %v", want, err)
		}
	}
}

// The event model reads the verified function's own top-level statements.
// System instructions reached through a call, under a conditional, or
// beside a register read are outside it: such a body is never proven.
func TestE2ENativeSystemEffectsBeyondTheModelStayTrusted(t *testing.T) {
	const source = `
package hypervisor

fn sync() -> () {
  arm64.dsb_ish()
  arm64.isb()
}

fn through_call(slot: [* align 8]u64, descriptor: u64) -> () {
  assert(len(slot) >= u32(1))
  slot[0] = descriptor
  sync()
}

fn under_conditional(flush: u64) -> () {
  flush != u64(0) ? { arm64.tlbi_vmalls12e1is() } | { }
  arm64.isb()
}

fn with_read() -> u64 {
  arm64.isb()
  arm64.read_cntvct_el0()
}
`
	tgt := target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64}
	model, joined, _ := nativeModelWithTarget(t, "beyond.oak", source, &tgt)
	if verdict := model.NativeVerdicts["sync"]; verdict.Kind != asm.VerdictProven || !slices.Equal(verdict.SystemEffects, []string{"dsb ish", "isb"}) {
		t.Fatalf("sync verdict = %s %q (%s), want proven as dsb ish; isb\n%s", verdict.Kind, verdict.SystemEffects, verdict.Message, joined)
	}
	for _, name := range []string{"through_call", "under_conditional", "with_read"} {
		verdict, present := model.NativeVerdicts[name]
		if !present {
			t.Fatalf("%s was not lowered natively: no verdict to hold\n%s", name, joined)
		}
		t.Logf("%s: %s", name, verdict.Message)
		if verdict.Kind != asm.VerdictTrusted || len(verdict.SystemEffects) != 0 {
			t.Fatalf("%s verdict = %s %q (%s), want trusted\n%s", name, verdict.Kind, verdict.SystemEffects, verdict.Message, joined)
		}
	}
}

// The native backend keeps a load where the source has it, and the proof
// says so: a load before a barrier and a load after it are two different
// bodies, each proven against its own source. A fence the source reaches
// under a conditional is compared against no barrier, so that body is not
// proven; an atomic access is emitted at the strength its order asks.
func TestE2ENativeLoadsFencesAndOrderingVerdicts(t *testing.T) {
	const source = `
package hypervisor

fn load_then_sync(v: [* align 8]u64) -> () {
  assert(len(v) >= u32(1))
  x: u64 = v[0]
  arm64.isb()
  arm64.write_hcr_el2(x)
}

fn sync_then_load(v: [* align 8]u64) -> () {
  assert(len(v) >= u32(1))
  arm64.isb()
  x: u64 = v[0]
  arm64.write_hcr_el2(x)
}

fn fence_if(c: u64) -> () {
  c > u64(0) ? { atomic_fence_seq_cst() } | { }
}

fn fence_always() -> () {
  atomic_fence_seq_cst()
}

fn observe(cells: [*]Atomic[u64], i: u32) -> u64 {
  atomic_load_acquire(cells[i])
}

fn publish(cells: [*]Atomic[u64], i: u32, value: u64) -> u64 {
  atomic_store_release(cells[i], value)
  value
}

fn bump(cells: [*]Atomic[u64], i: u32) -> u64 {
  atomic_fetch_add_acq_rel(cells[i], u64(1))
}
`
	tgt := target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64}
	model, joined, _ := nativeModelWithTarget(t, "placed.oak", source, &tgt)
	for _, name := range []string{"load_then_sync", "sync_then_load"} {
		verdict := model.NativeVerdicts[name]
		if verdict.Kind != asm.VerdictProven || !slices.Equal(verdict.SystemEffects, []string{"isb", "msr hcr_el2"}) {
			t.Fatalf("%s verdict = %s %q (%s), want proven as isb; msr hcr_el2\n%s", name, verdict.Kind, verdict.SystemEffects, verdict.Message, joined)
		}
	}
	if verdict := model.NativeVerdicts["fence_always"]; verdict.Kind != asm.VerdictProven || !slices.Equal(verdict.SystemEffects, []string{"dmb ish"}) {
		t.Fatalf("fence_always verdict = %s %q (%s), want proven as dmb ish\n%s", verdict.Kind, verdict.SystemEffects, verdict.Message, joined)
	}
	if verdict, present := model.NativeVerdicts["fence_if"]; !present || verdict.Kind != asm.VerdictTrusted {
		t.Fatalf("fence_if verdict = %s (%s), want trusted\n%s", verdict.Kind, verdict.Message, joined)
	}
	for _, name := range []string{"observe", "publish", "bump"} {
		if verdict := model.NativeVerdicts[name]; verdict.Kind != asm.VerdictProven {
			t.Fatalf("%s verdict = %s (%s), want proven: the backend emits the table's form\n%s", name, verdict.Kind, verdict.Message, joined)
		}
	}
}
