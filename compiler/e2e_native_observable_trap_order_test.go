package compiler

import (
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"github.com/SCKelemen/oak/asm"
)

func TestDarwinTrapBeforeLaterArgumentEffect(t *testing.T) {
	requireDarwinArm64Host(t)
	const source = `
bump: (v:[*]u32): u32 {
  v[0] = v[0] + u32(1)
  v[0]
}
Row: type = struct { cells: [1]u32 }
pub next: (v:[*]u32): u32 { v[0] = v[0] + 1; u32(0) }
pub checked_receiver: (rows: [*]Row, i:u32, v:[*]u32): u32 = rows[i].cells[next(v)]
checked_index: (v:[*]u32,i:u32): u32 = v[i] + bump(v)
checked_div: (v:[*]u32,d:u32): u32 = u32(11) / d + bump(v)
`
	// The parent can read an observable write even after the child traps.
	// The successful inputs force both calls to perform the write, too.
	const harness = `
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#include <signal.h>
#include <stdint.h>
typedef struct { uint32_t *base; uint32_t len; } Span;
typedef struct { uint32_t cells[1]; } Row;
typedef struct { Row *base; uint32_t len; } Rows;
extern uint32_t oak_checked_receiver(Rows,uint32_t,Span);
extern uint32_t oak_checked_div(Span,uint32_t);
extern uint32_t oak_checked_index(Span,uint32_t);
static void trapped(int signal_number) { (void)signal_number; _exit(47); }
int main(void) {
  uint32_t *cell=mmap(0,4096,PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANON,-1,0);
  if (cell==MAP_FAILED) return 1;
  Span v={cell,1};
  *cell=1; if (oak_checked_index(v,0)!=3 || *cell!=2) return 2;
  *cell=1; if (oak_checked_div(v,1)!=13 || *cell!=2) return 3;
  Row row={{42}}; Rows rows={&row,1};
  *cell=1; if (oak_checked_receiver(rows,0,v)!=42 || *cell!=2) return 7;
  for (int i=0; i<3; i++) {
    *cell=1;
    pid_t child=fork();
    if (child<0) return 4;
    if (child==0) {
      signal(SIGTRAP,trapped); signal(SIGILL,trapped); signal(SIGABRT,trapped);
      if (i==0) oak_checked_index(v,1);
      else if (i==1) oak_checked_div(v,0);
      else oak_checked_receiver(rows,1,v);
      _exit(0);
    }
    int status;
    if (waitpid(child,&status,0)!=child || !WIFEXITED(status) || WEXITSTATUS(status)!=47) return 5;
    if (*cell!=1) return 6;
  }
  return 0;
}
`
	checkDarwinIndexObjects(t, source, harness)
}

func TestDarwinNegativeIndexInLongSpan(t *testing.T) {
	requireDarwinArm64Host(t)
	const source = `
pub read: (v: []u8, i: i32): u8 = v[i]
pub write: (v: [*]u8, i: i32): () { v[i] = 42 }
`
	// Reserve the advertised extent. Only the first and last pages need
	// physical storage. Interpreting -2 as a u32 would hit a mapped byte.
	const harness = `
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#include <signal.h>
#include <stdint.h>
typedef struct { uint8_t *base; uint32_t len; } Span;
extern uint8_t oak_read(Span, int32_t);
extern void oak_write(Span, int32_t);
static void trapped(int sig) { (void)sig; _exit(47); }
int main(void) {
  uint8_t *data = mmap(0, UINT32_MAX, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANON, -1, 0);
  if (data == MAP_FAILED) return 1;
  Span v = { data, UINT32_MAX };
  data[UINT32_MAX - 1] = 7;
  oak_write(v, 0);
  if (oak_read(v, 0) != 42) return 2;
  for (int write = 0; write < 2; write++) {
    pid_t child = fork();
    if (child < 0) return 3;
    if (child == 0) {
      signal(SIGTRAP, trapped); signal(SIGILL, trapped);
      if (write) oak_write(v, -2); else (void)oak_read(v, -2);
      _exit(0);
    }
    int status;
    if (waitpid(child, &status, 0) != child || !WIFEXITED(status) || WEXITSTATUS(status) != 47) return 4;
  }
  return 0;
}
`
	checkDarwinIndexObjects(t, source, harness)
}

func checkDarwinIndexObjects(t *testing.T, source, harness string) {
	t.Helper()
	comp := New().WithSource("trap_order.oak", source)
	dir := t.TempDir()
	c, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	obj, err := comp.WithVerifiedProfile().EmitNativeObject(asm.MachO).Get()
	if err != nil {
		t.Fatal(err)
	}
	for name, data := range map[string][]byte{"caller.c": []byte(harness), "generated.c": []byte(c), "native.o": obj} {
		if err := os.WriteFile(filepath.Join(dir, name), data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	for _, body := range []string{"generated.c", "native.o"} {
		t.Run(body, func(t *testing.T) {
			exe := filepath.Join(dir, body+".check")
			// The harness calls the program's private functions by symbol
			// (oak_checked_div, oak_checked_index), which the emitted C
			// keeps internal unless it is compiled with OAK_ALL_SYMBOLS
			// (docs/spec/90-backend.md section 9a). The native object
			// carries assembly and keeps every function external.
			cmd := exec.Command("clang", "-std=c99", "-O1", "-Wno-parentheses-equality", keepPrivateSymbols, "caller.c", body, "-o", exe)
			cmd.Dir = dir
			if out, err := cmd.CombinedOutput(); err != nil {
				t.Fatalf("linking: %v\n%s", err, out)
			}
			if out, err := exec.Command(exe).CombinedOutput(); err != nil {
				t.Fatalf("running the index harness: %v\n%s", err, out)
			}
		})
	}
}
