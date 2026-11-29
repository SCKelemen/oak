package compiler

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// The thread-safety contract of the intrusive package (stdlib/README.md,
// "Concurrency"): a container has one writer at a time; containers over
// different hook arrays are independent, including two memberships of the
// same elements; readers may share a container while nobody writes it.
// The harness runs exactly those patterns on pthreads: one thread churns a
// list while another churns a red-black tree over the same element indices
// (distinct hook arrays), then four threads search the finished tree at
// once. Under ThreadSanitizer any write the contract does not account for
// (hidden global state, a store by a read-only function) is a reported
// race.
const intrusiveThreadedProgram = `package main

import("intrusive")

pub list_worker: (links: [*]intrusive.Link, n: u32, rounds: u32): u32 {
  intrusive.links_init(links)
  r: u32 = 0
  while r < rounds {
    i: u32 = 0
    while i < n {
      (i + r) % u32(2) == u32(0) ? { intrusive.list_push_back(links, n, i) } | { intrusive.list_push_front(links, n, i) }
      i = i + u32(1)
    }
    assert(intrusive.list_validate(links, n))
    i = u32(0)
    while i < n {
      intrusive.list_unlink(links, (i * u32(7) + r) % n)
      i = i + u32(1)
    }
    assert(intrusive.list_is_empty(links, n))
    r = r + u32(1)
  }
  intrusive.list_size(links, n)
}

pub tree_worker: (nodes: [*]intrusive.TreeNode, n: u32, rounds: u32): u32 {
  intrusive.tree_init(nodes, n)
  r: u32 = 0
  while r < rounds {
    i: u32 = 0
    while i < n {
      intrusive.tree_node_init(nodes, i, intrusive.hash_mix(u64(i + r)))
      intrusive.rb_insert_equal(nodes, n, i)
      i = i + u32(1)
    }
    assert(intrusive.rb_validate(nodes, n))
    r + u32(1) < rounds ? {
      i = u32(0)
      while i < n {
        intrusive.rb_erase(nodes, n, (i * u32(7) + r) % n)
        i = i + u32(1)
      }
    }
    r = r + u32(1)
  }
  intrusive.tree_size(nodes, n)
}

// tree_reader only reads: any number may run while no thread writes.
pub tree_reader: (nodes: [*]intrusive.TreeNode, n: u32, rounds: u32): u64 {
  found: u64 = 0
  r: u32 = 0
  while r < rounds {
    i: u32 = 0
    while i < n {
      intrusive.tree_find(nodes, n, intrusive.tree_key(nodes, i)) != intrusive.NIL ? { found = found + u64(1) }
      i = i + u32(1)
    }
    x: u32 = intrusive.tree_first(nodes, n)
    while x != intrusive.NIL {
      found = found + u64(1)
      x = intrusive.tree_next(nodes, n, x)
    }
    r = r + u32(1)
  }
  found
}

main: (): i32 {
  0
}
`

const intrusiveThreadedHarness = `
#include <pthread.h>
#include <stdio.h>
#define E 512u
#ifndef ROUNDS
#define ROUNDS 400u
#endif
static oak_intrusive__Link list_hooks[E + 1];
static oak_intrusive__TreeNode tree_hooks[E + 1];
static void *run_list(void *a) { *(u32 *)a = oak_list_worker((oak_span_oak_intrusive_Link){ list_hooks, E + 1 }, E, ROUNDS); return NULL; }
static void *run_tree(void *a) { *(u32 *)a = oak_tree_worker((oak_span_oak_intrusive_TreeNode){ tree_hooks, E + 1 }, E, ROUNDS); return NULL; }
static void *run_reader(void *a) { *(u64 *)a = oak_tree_reader((oak_span_oak_intrusive_TreeNode){ tree_hooks, E + 1 }, E, ROUNDS / 8u); return NULL; }
int harness_main(void) {
  pthread_t a, b, readers[4];
  u32 list_left = 99, tree_left = 0;
  u64 found[4];
  if (pthread_create(&a, NULL, run_list, &list_left) != 0) return 20;
  if (pthread_create(&b, NULL, run_tree, &tree_left) != 0) return 21;
  pthread_join(a, NULL); pthread_join(b, NULL);
  if (list_left != 0 || tree_left != E) { printf("left %u %u\n", list_left, tree_left); return 2; }
  for (int i = 0; i < 4; i++) if (pthread_create(&readers[i], NULL, run_reader, &found[i]) != 0) return 22;
  for (int i = 0; i < 4; i++) pthread_join(readers[i], NULL);
  for (int i = 0; i < 4; i++) if (found[i] != (u64)(ROUNDS / 8u) * 2u * E) { printf("reader %d found %llu\n", i, (unsigned long long)found[i]); return 3; }
  printf("intrusive ok\n");
  return 0;
}
`

func runIntrusiveHarness(t *testing.T, name string, ccFlags ...string) (string, int) {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/intrusive-threads\noak 0.1.0\n",
		"main.oak": intrusiveThreadedProgram,
	})
	code, err := New().WithPackageDir(root).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	cPath := filepath.Join(dir, name+".c")
	binPath := filepath.Join(dir, name)
	// The generated C has its own main; the harness's entry point replaces it.
	source := "#define main oak_generated_main\n" + code + "\n#undef main\n" + intrusiveThreadedHarness + "\nint main(void) { return harness_main(); }\n"
	if err := os.WriteFile(cPath, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	args := append([]string{"-std=c11", "-O2", "-pthread", "-Wno-parentheses-equality"}, ccFlags...)
	args = append(args, "-o", binPath, cPath)
	if out, err := exec.Command(cc, args...).CombinedOutput(); err != nil {
		if len(ccFlags) > 0 {
			t.Skipf("cc does not accept %v: %s", ccFlags, out)
		}
		t.Fatalf("cc: %v\n%s", err, out)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 300*time.Second)
	defer cancel()
	out, err := exec.CommandContext(ctx, binPath).CombinedOutput()
	if ctx.Err() == context.DeadlineExceeded {
		t.Fatalf("%s did not finish:\n%s", name, out)
	}
	if err != nil {
		if exitErr, ok := err.(*exec.ExitError); ok {
			return string(out), exitErr.ExitCode()
		}
		t.Fatal(err)
	}
	return string(out), 0
}

func TestE2EStdlibIntrusiveThreaded(t *testing.T) {
	skipInShort(t)
	out, code := runIntrusiveHarness(t, "intrusive_threads")
	if code != 0 || !strings.Contains(out, "intrusive ok") {
		t.Fatalf("exit %d:\n%s", code, out)
	}
}

func TestE2EStdlibIntrusiveThreadSanitizer(t *testing.T) {
	skipInShort(t)
	out, code := runIntrusiveHarness(t, "intrusive_tsan", "-fsanitize=thread", "-g", "-O1", "-DROUNDS=64u")
	if code != 0 || !strings.Contains(out, "intrusive ok") || strings.Contains(out, "WARNING: ThreadSanitizer") {
		t.Fatalf("exit %d:\n%s", code, out)
	}
}
