package borrowchecker

import "testing"

const bufferFFIPrelude = `malloc: (n: c.Size): c.Ptr = c.extern("malloc")
free: (p: c.Ptr): () = c.extern("free")
`

func TestBufferCustodyControlFlowRejectsRepeatedOrPostConsumeUse(t *testing.T) {
	cases := map[string]string{
		"disown directly in while loop": bufferFFIPrelude + `
main: (): i32 {
  p: c.Ptr = malloc(c.Size(u32(64)))
  i: u32 = 0
  unsafe {
    b: Buffer[u8] = c.own[u8](p, u32(64))
    while i < u32(2) {
      free(c.disown(b))
      i = i + u32(1)
    }
  }
  0
}`,
		"span then disown in while loop": bufferFFIPrelude + `
main: (): i32 {
  p: c.Ptr = malloc(c.Size(u32(64)))
  i: u32 = 0
  r: i32 = 0
  unsafe {
    b: Buffer[u8] = c.own[u8](p, u32(64))
    while i < u32(2) {
      true ? {
        s: [*]u8 = span(&b)
        s[0] = u8(1)
        r = r + i32(s[0])
      }
      free(c.disown(b))
      i = i + u32(1)
    }
  }
  r
}`,
		"disown in one conditional arm inside while loop": bufferFFIPrelude + `
main: (): i32 {
  p: c.Ptr = malloc(c.Size(u32(64)))
  i: u32 = 0
  unsafe {
    b: Buffer[u8] = c.own[u8](p, u32(64))
    while i < u32(2) {
      i == u32(0) ? { free(c.disown(b)) } | {}
      i = i + u32(1)
    }
  }
  0
}`,
		"disown in inner loop with break repeats in outer loop": bufferFFIPrelude + `
main: (): i32 {
  p: c.Ptr = malloc(c.Size(u32(64)))
  i: u32 = 0
  unsafe {
    b: Buffer[u8] = c.own[u8](p, u32(64))
    while i < u32(2) {
      j: u32 = 0
      while j < u32(2) {
        free(c.disown(b))
        break
      }
      i = i + u32(1)
    }
  }
  0
}`,
		"use after breaking conditional disown": bufferFFIPrelude + `
main: (): i32 {
  p: c.Ptr = malloc(c.Size(u32(64)))
  i: u32 = 0
  unsafe {
    b: Buffer[u8] = c.own[u8](p, u32(64))
    while i < u32(2) {
      i == u32(0) ? { free(c.disown(b)); break } | {}
      i = i + u32(1)
    }
    free(c.disown(b))
  }
  0
}`,
	}
	for name, src := range cases {
		t.Run(name, func(t *testing.T) {
			bc := checkTyped(t, src)
			if got := countDiagnosticsWithCode(bc, string(CodeResourceUsedAfterConsume)); got == 0 {
				t.Fatalf("expected OAK-B0111, got: %s", diagText(bc))
			}
		})
	}
}

func TestBufferCustodyControlFlowAcceptsDisjointArmsAndFreshLoopBuffers(t *testing.T) {
	cases := map[string]string{
		"disown in both arms of conditional": bufferFFIPrelude + `
use: (flag: Bool): i32 {
  p: c.Ptr = malloc(c.Size(u32(64)))
  unsafe {
    b: Buffer[u8] = c.own[u8](p, u32(64))
    flag ? { free(c.disown(b)) } | { free(c.disown(b)) }
  }
  0
}`,
		"disown before unconditional break in loop": bufferFFIPrelude + `
main: (): i32 {
  p: c.Ptr = malloc(c.Size(u32(64)))
  i: u32 = 0
  unsafe {
    b: Buffer[u8] = c.own[u8](p, u32(64))
    while i < u32(2) {
      free(c.disown(b))
      break
    }
  }
  0
}`,
		"fresh buffer per loop iteration with early breaking disown": bufferFFIPrelude + `
main: (): i32 {
  i: u32 = 0
  unsafe {
    while i < u32(2) {
      p: c.Ptr = malloc(c.Size(u32(64)))
      b: Buffer[u8] = c.own[u8](p, u32(64))
      i == u32(1) ? { free(c.disown(b)); break } | {}
      free(c.disown(b))
      i = i + u32(1)
    }
  }
  0
}`,
	}
	for name, src := range cases {
		t.Run(name, func(t *testing.T) {
			bc := checkTyped(t, src)
			if len(bc.Errors()) != 0 {
				t.Fatalf("expected no errors, got: %s", diagText(bc))
			}
		})
	}
}
