package toolchain

import (
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
)

// stackProbeFlag is what asks clang and gcc to probe a frame as they
// allocate it, and stackGuardPage what tells gcc for AArch64 to probe every
// 4 KiB page (docs/spec/90-backend.md §2c).
const (
	stackProbeFlag = "-fstack-clash-protection"
	stackGuardPage = "--param=stack-clash-protection-guard-size=12"
)

// Every driver Resolve returns for a Linux target asks for stack probes,
// and none does for another target: there a clang that does not implement
// the flag prints `argument unused` for every build
// (docs/spec/90-backend.md §2c; review: redteam-memory-safety MS-16,
// c-backend CB-20). Nothing asked before, and a frame larger than the guard
// page below a Linux stack was allocated by one subtraction.
func TestStackProbesAskedOfEveryDriver(t *testing.T) {
	type standIn struct {
		kind string
		look Lookup
		env  map[string]string
	}
	for _, tgt := range target.Supported() {
		if tgt.CoreWasm() {
			continue // Oak's own emitter: no C compiler is driven
		}
		// The stand-in drivers of one target: the user's OAK_CC, zig, a
		// cross clang (with a sysroot, which a hosted target needs), the
		// GNU cross compilers by each of the target's prefixes, and cc for
		// the host.
		drivers := []standIn{
			{"explicit", lookupOf("mycc", "zig", "clang"), map[string]string{"OAK_CC": "mycc", "OAK_CFLAGS": "-fno-stack-clash-protection -O2"}},
			{"zig", lookupOf("zig", "clang"), nil},
			{"clang", lookupOf("clang"), map[string]string{"OAK_SYSROOT": "/sysroots/target"}},
		}
		for _, prefix := range tgt.GNUPrefixes() {
			drivers = append(drivers, standIn{"gnu", lookupOf(prefix + "gcc"), nil})
		}
		if tgt.IsHost() {
			drivers = append(drivers, standIn{"host", lookupOf("cc", "zig", "clang"), nil})
		}
		want := tgt.OS == target.OSLinux
		if got := slices.Contains(StackProbeFlags(tgt), stackProbeFlag); got != want {
			t.Errorf("StackProbeFlags(%s) = %v, want the flag: %v", tgt, StackProbeFlags(tgt), want)
		}
		for _, c := range drivers {
			d, err := Resolve(tgt, Options{}, c.look, envOf(c.env))
			if err != nil {
				t.Errorf("%s with %s: %v", tgt, c.kind, err)
				continue
			}
			if d.Kind != c.kind {
				t.Errorf("%s: resolved %s (%s), want the %s driver", tgt, d.Kind, d.Command(), c.kind)
				continue
			}
			count, page := 0, 0
			for _, arg := range d.Args {
				if arg == stackProbeFlag {
					count++
				}
				if arg == stackGuardPage {
					page++
				}
			}
			if want && count != 1 {
				t.Errorf("%s with %s: the driver must pass %s once: %s", tgt, c.kind, stackProbeFlag, d.Command())
			}
			if !want && count != 0 {
				t.Errorf("%s with %s: no compiler for this target implements %s: %s", tgt, c.kind, stackProbeFlag, d.Command())
			}
			// gcc for AArch64 probes a guard of 64 KiB unless it is told
			// 4 KiB, and only the driver known to be gcc can be told.
			if wantPage := want && c.kind == "gnu" && tgt.Arch == target.ArchArm64; wantPage && page != 1 || !wantPage && page != 0 {
				t.Errorf("%s with %s: %s is for a GNU compiler for linux/arm64 and no other driver: %s", tgt, c.kind, stackGuardPage, d.Command())
			}
			if want && c.kind == "explicit" {
				// After OAK_CFLAGS, as the dialect is: the last of two
				// contrary flags is the one a compiler takes.
				if text := strings.Join(d.Args, " "); !strings.HasPrefix(text, c.env["OAK_CFLAGS"]+" ") || !strings.HasSuffix(text, " "+stackProbeFlag) {
					t.Errorf("%s with OAK_CC: stack probes must follow OAK_CFLAGS: %s", tgt, d.Command())
				}
			}
		}
	}
}
