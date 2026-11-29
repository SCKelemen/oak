package main

import (
	"fmt"
	"testing"
	"testing/synctest"
	"unsafe"
)

// Pause at the same registry Load used by both ABI search functions. The
// search keeps its Go reference while another caller closes and recompiles.
func TestRegexCloseDuringLookup(t *testing.T) {
	for before := 0; before <= 2; before++ {
		t.Run(fmt.Sprintf("%d readers acquired before close", before), func(t *testing.T) {
			synctest.Test(t, func(t *testing.T) {
				expr := []byte("a+")
				old := oak_regex_compile(unsafe.Pointer(&expr[0]), 2)
				if old < 0 {
					t.Fatal("compile a+")
				}
				defer oak_regex_close(old)
				expr[0] = 'b'
				text := []byte("aa")
				ptr := unsafe.Pointer(&text[0])
				release := make(chan struct{})
				type observation struct {
					open, matched bool
					expr          string
				}
				startReader := func() <-chan observation {
					c := make(chan observation, 1)
					go func() {
						re, open := patterns.get(int64(old))
						<-release
						if !open {
							c <- observation{}
							return
						}
						c <- observation{open, re.Match(text), re.String()}
					}()
					synctest.Wait()
					return c
				}
				var readers []<-chan observation
				for range before {
					readers = append(readers, startReader())
				}
				oak_regex_close(old)
				fresh := oak_regex_compile(unsafe.Pointer(&expr[0]), 2)
				if fresh < 0 {
					t.Fatal("compile b+")
				}
				defer oak_regex_close(fresh)
				oak_regex_close(old)
				for len(readers) < 2 {
					readers = append(readers, startReader())
				}
				close(release)
				for i, reader := range readers {
					want := observation{}
					if i < before {
						want = observation{true, true, "a+"}
					}
					if got := <-reader; got != want {
						t.Fatalf("reader %d: got %+v want %+v", i, got, want)
					}
				}
				bounds := [2]uint32{31, 47}
				if got := oak_regex_find(old, ptr, 2, unsafe.Pointer(&bounds), 2); got != -1 || bounds != [2]uint32{31, 47} {
					t.Fatalf("stale find returned %d, bounds %v", got, bounds)
				}
				if oak_regex_match(old, ptr, 2) != -1 || oak_regex_match(fresh, ptr, 2) != 0 {
					t.Fatal("old and new handles were not isolated")
				}
				if got := oak_regex_find(fresh, unsafe.Pointer(&expr[0]), 2, unsafe.Pointer(&bounds), 2); got != 1 || bounds != [2]uint32{0, 1} {
					t.Fatalf("fresh find returned %d, bounds %v", got, bounds)
				}
			})
		})
	}
}
