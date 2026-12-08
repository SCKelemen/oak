package main

import (
	"strings"
	"testing"
)

// `oak vet` lists the root module by default and the dependencies under
// --deps (or its --all alias), without changing the exit status.
func TestVetRootScopeFlagsOptIn(t *testing.T) {
	module := writeTree(t, map[string]string{
		"oak.mod": "module example.com/app\n",
		"main.oak": `package main

import("strings")

main: (): i32 {
  x := strings.ascii_lower(u8(65))
  i32_bits_u32(u32(x))
}
`,
	})

	code, out := oak(t, "vet", module)
	if code != 0 {
		t.Fatalf("oak vet: exit %d\n%s", code, out)
	}
	if strings.Contains(out, "<stdlib>") || strings.Contains(out, "warning[") {
		t.Errorf("default vet lists dependency findings:\n%s", out)
	}
	if !strings.Contains(out, "no recorded assumptions in the root module") {
		t.Errorf("default vet does not name the root module:\n%s", out)
	}
	if !strings.Contains(out, "in dependencies; use --deps to list them") {
		t.Errorf("default vet does not count the dependencies:\n%s", out)
	}

	depsCode, depsOut := oak(t, "vet", "--deps", module)
	if depsCode != 0 {
		t.Fatalf("oak vet --deps: exit %d\n%s", depsCode, depsOut)
	}
	if !strings.Contains(depsOut, "<stdlib>") || !strings.Contains(depsOut, "warning[") {
		t.Errorf("--deps does not list dependency findings:\n%s", depsOut)
	}
	if strings.Contains(depsOut, "in dependencies; use --deps") {
		t.Errorf("--deps hides its own listing behind the default summary:\n%s", depsOut)
	}

	allCode, allOut := oak(t, "vet", "--all", module)
	if allCode != depsCode || allOut != depsOut {
		t.Errorf("--all is not --deps:\nexit %d vs %d\n%s\n%s", allCode, depsCode, allOut, depsOut)
	}
}

// A dependency's own recorded assumptions do not change the root's exit
// status, and root findings still do.
func TestVetRootScopeExitStatus(t *testing.T) {
	dep := writeTree(t, map[string]string{
		"app/oak.mod":  "module example.com/app\noak 0.1.0\nrequire example.com/lib 1.0.0\nreplace example.com/lib => ../lib\n",
		"app/main.oak": "package main\nimport(\"example.com/lib\")\nmain: (): i32 = i32_bits_u32(lib.spin(u32(3)))\n",
		"lib/oak.mod":  "module example.com/lib\noak 0.1.0\n",
		"lib/lib.oak": `package lib
pub spin: (n: u32): u32 {
  i: u32 = 0
  while i < n {
    i = i + 1
    n = n - 1
  }
  i
}
`,
	})
	app := dep + "/app"
	if code, out := oak(t, "vet", "--profile", "strict", app); code != 0 || !strings.Contains(out, "no recorded assumptions in the root module") {
		t.Errorf("a dependency warning rejected the root: exit %d\n%s", code, out)
	}

	root := writeTree(t, map[string]string{
		"oak.mod": "module example.com/app\n",
		"main.oak": `package main

spin: (n: u32): u32 {
  i: u32 = 0
  while i < n {
    i = i + 1
    n = n - 1
  }
  i
}

main: (): i32 = i32_bits_u32(spin(u32(3)))
`,
	})
	if code, out := oak(t, "vet", "--profile", "strict", root); code != 1 || !strings.Contains(out, "OAK-D0103") {
		t.Errorf("the root's strict warning did not reject: exit %d\n%s", code, out)
	}
}
