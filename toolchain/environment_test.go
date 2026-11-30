package toolchain

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// driverKinds are the kinds Resolve gives a driver, and one it does not.
var driverKinds = []string{"explicit", "host", "zig", "clang", "gnu", "another"}

// keyed reports whether a driver of the kind has the variable in its part of
// a build-cache key: setting it changes the identity.
func keyed(kind, name string) bool {
	return EnvironmentIdentity(kind, nil) != EnvironmentIdentity(kind, []string{name + "=value"})
}

// A variable in a driver's list is in the key by name and value, and one
// that is not set is told apart from one that is empty
// (docs/spec/115-tooling.md §3.1): the same C compiled under two values of
// MACOSX_DEPLOYMENT_TARGET or SDKROOT is two executables.
func TestEnvironmentIdentityTellsUnsetEmptyAndSet(t *testing.T) {
	for _, kind := range driverKinds {
		names := keyedEnvironment(kind)
		if len(names) == 0 {
			t.Fatalf("%s: no variables", kind)
		}
		for _, name := range names {
			seen := map[string]string{}
			for _, environ := range [][]string{nil, {name + "="}, {name + "=first"}, {name + "=second"}, {name + "=first", "UNRELATED=1"}} {
				identity := EnvironmentIdentity(kind, environ)
				if identity != EnvironmentIdentity(kind, slices.Clone(environ)) {
					t.Fatalf("%s %s: the identity of %q is not stable", kind, name, environ)
				}
				state := strings.Join(environ[:min(len(environ), 1)], "")
				if earlier, ok := seen[identity]; ok && earlier != state {
					t.Errorf("%s: %q and %q have one identity", kind, earlier, state)
				}
				seen[identity] = state
			}
			if len(seen) != 4 {
				t.Errorf("%s %s: %d identities for unset, empty and two values, want 4", kind, name, len(seen))
			}
		}
	}
}

// Each kind of driver has its own list; `cc` on PATH and OAK_CC, whose
// compiler is not known, have them all; and what says where temporary
// files go, where the user is, or what the terminal is belongs to none, or
// every new terminal would miss the cache.
func TestEnvironmentIdentityIsTheDriversList(t *testing.T) {
	for _, tc := range []struct {
		kind       string
		holds, not []string
	}{
		{"clang",
			[]string{"SDKROOT", "MACOSX_DEPLOYMENT_TARGET", "IPHONEOS_DEPLOYMENT_TARGET", "DEVELOPER_DIR", "TOOLCHAINS", "CPATH", "C_INCLUDE_PATH", "LIBRARY_PATH", "COMPILER_PATH", "CCC_OVERRIDE_OPTIONS", "SOURCE_DATE_EPOCH", "ZERO_AR_DATE", "LLD_VERSION", "LD_RUN_PATH"},
			[]string{"GCC_EXEC_PREFIX", "GCC_COMPARE_DEBUG", "ZIG_LIB_DIR", "ZIG_LIBC", "NIX_LDFLAGS"}},
		{"gnu",
			[]string{"CPATH", "C_INCLUDE_PATH", "LIBRARY_PATH", "COMPILER_PATH", "GCC_EXEC_PREFIX", "GCC_COMPARE_DEBUG", "SOURCE_DATE_EPOCH", "GNUTARGET", "LDEMULATION", "LD_RUN_PATH"},
			[]string{"SDKROOT", "MACOSX_DEPLOYMENT_TARGET", "DEVELOPER_DIR", "CCC_OVERRIDE_OPTIONS", "ZIG_LIB_DIR", "ZIG_LIBC"}},
		{"zig",
			[]string{"ZIG_LIB_DIR", "ZIG_LIBC", "NIX_CFLAGS_COMPILE", "NIX_CFLAGS_LINK", "NIX_LDFLAGS", "CPATH", "C_INCLUDE_PATH", "LIBRARY_PATH", "CCC_OVERRIDE_OPTIONS", "SDKROOT", "MACOSX_DEPLOYMENT_TARGET", "SOURCE_DATE_EPOCH"},
			[]string{"GCC_EXEC_PREFIX", "GCC_COMPARE_DEBUG", "ZIG_GLOBAL_CACHE_DIR", "ZIG_LOCAL_CACHE_DIR", "ZIG_VERBOSE_CC", "ZIG_PROGRESS"}},
	} {
		for _, name := range tc.holds {
			if !keyed(tc.kind, name) {
				t.Errorf("%s: %s is not in the key", tc.kind, name)
			}
		}
		for _, name := range tc.not {
			if keyed(tc.kind, name) {
				t.Errorf("%s: %s is in the key", tc.kind, name)
			}
		}
	}
	all := slices.Concat(gccEnvironment, clangEnvironment, zigEnvironment, linkEnvironment)
	for _, kind := range []string{"explicit", "host", "another", ""} {
		for _, name := range all {
			if !keyed(kind, name) {
				t.Errorf("%s: %s is not in the key of a compiler that is not known", kind, name)
			}
		}
	}
	for _, kind := range driverKinds {
		for _, name := range []string{"TMPDIR", "TEMP", "TMP", "PWD", "OLDPWD", "PATH", "HOME", "USER", "SHLVL", "TERM", "COLUMNS", "LANG", "LC_ALL", "LC_CTYPE", "LC_MESSAGES", "DEPENDENCIES_OUTPUT", "SUNPRO_DEPENDENCIES", "CPLUS_INCLUDE_PATH", "OBJC_INCLUDE_PATH", "OAKCACHE", "OAK_CC", "OAK_CFLAGS"} {
			if keyed(kind, name) {
				t.Errorf("%s: %s is in the key", kind, name)
			}
		}
	}
}

// OAK_CC_ENV names more variables, for a compiler that reads its own: they
// are keyed as the listed ones are, whatever the order or the white space
// that names them.
func TestEnvironmentIdentityNamedVariables(t *testing.T) {
	for _, kind := range driverKinds {
		if keyed(kind, "WRAPPER_MODE") {
			t.Fatalf("%s: a variable nothing names is in the key", kind)
		}
		named := func(environ ...string) string {
			return EnvironmentIdentity(kind, append([]string{"OAK_CC_ENV=WRAPPER_MODE  WRAPPER_LEVEL"}, environ...))
		}
		unset, empty, fast, slow := named(), named("WRAPPER_MODE="), named("WRAPPER_MODE=fast"), named("WRAPPER_MODE=slow")
		if unset == empty || empty == fast || fast == slow || unset == fast {
			t.Errorf("%s: a named variable's states share an identity", kind)
		}
		if named("WRAPPER_LEVEL=fast") == fast {
			t.Errorf("%s: two named variables with one value share an identity", kind)
		}
		if named("UNRELATED=1", "WRAPPER_MODE=fast") != fast {
			t.Errorf("%s: a variable OAK_CC_ENV does not name changed the identity", kind)
		}
		for _, spelling := range []string{"WRAPPER_LEVEL WRAPPER_MODE", "\tWRAPPER_MODE\nWRAPPER_LEVEL WRAPPER_MODE ", "WRAPPER_MODE WRAPPER_LEVEL CPATH", "WRAPPER_MODE WRAPPER_LEVEL A=B"} {
			if got := EnvironmentIdentity(kind, []string{"OAK_CC_ENV=" + spelling, "WRAPPER_MODE=fast"}); got != fast {
				t.Errorf("%s: OAK_CC_ENV=%q names another set:\n%s", kind, spelling, got)
			}
		}
		if EnvironmentIdentity(kind, []string{"OAK_CC_ENV=WRAPPER_MODE"}) == EnvironmentIdentity(kind, nil) {
			t.Errorf("%s: naming a variable that is not set leaves the identity as it was", kind)
		}
	}
}

// The identity is one line for each variable in name order, `NAME="value"`
// with the value quoted or `NAME` alone, so no value can pass for another
// variable's line, and of two entries for a name the later counts.
func TestEnvironmentIdentityForm(t *testing.T) {
	environ := []string{"OAK_CC_ENV=B_SET A_UNSET C_EMPTY D_LINES", "B_SET=old", "B_SET=1", "C_EMPTY=", "D_LINES=x\nE_FORGED=\"y\"", "=odd", "bare"}
	identity := EnvironmentIdentity("gnu", environ)
	lines := strings.Split(strings.TrimSuffix(identity, "\n"), "\n")
	var names []string
	for _, line := range lines {
		name, _, _ := strings.Cut(line, "=")
		names = append(names, name)
	}
	if !slices.IsSorted(names) {
		t.Errorf("the lines are not in name order:\n%s", identity)
	}
	for _, want := range []string{"A_UNSET", `B_SET="1"`, `C_EMPTY=""`, `D_LINES="x\nE_FORGED=\"y\""`, "CPATH", "GCC_EXEC_PREFIX"} {
		if !slices.Contains(lines, want) {
			t.Errorf("no line %s in:\n%s", want, identity)
		}
	}
	if len(lines) != len(keyedEnvironment("gnu"))+4 {
		t.Errorf("%d lines, want one for each listed and each named variable:\n%s", len(lines), identity)
	}
	forged := EnvironmentIdentity("gnu", []string{"OAK_CC_ENV=B_SET A_UNSET C_EMPTY D_LINES E_FORGED", "B_SET=1", "C_EMPTY=", "D_LINES=x", "E_FORGED=y"})
	if forged == identity {
		t.Error("a value that holds a line break passes for a second variable")
	}
}

// The chapter that specifies the build cache names every variable of the
// lists, and the variable that names more (docs/spec/115-tooling.md §3.1).
func TestEnvironmentListsAreInTheSpecification(t *testing.T) {
	chapter, err := os.ReadFile(filepath.Join("..", "docs", "spec", "115-tooling.md"))
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range append(keyedEnvironment("explicit"), "OAK_CC_ENV") {
		if !strings.Contains(string(chapter), "`"+name+"`") {
			t.Errorf("docs/spec/115-tooling.md does not name %s", name)
		}
	}
}
