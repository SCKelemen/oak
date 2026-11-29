// The Go twin of the concurrent Bloom benchmark: the same probes over
// []atomic.Uint64 with Or, goroutines for threads, the same key streams,
// and the same set-bit count at the end of each workload.
package main

import (
	"fmt"
	"math/bits"
	"os"
	"sync"
	"sync/atomic"
	"time"
)

const (
	keys    = 2000000
	samples = 5
	maxT    = 12
	probes  = 8
	seed    = 0x5eed
	golden  = 0x9E3779B97F4A7C15
)

func mix(x uint64) uint64 {
	x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9
	x = (x ^ (x >> 27)) * 0x94D049BB133111EB
	return x ^ (x >> 31)
}

func key(stream uint64, i uint32) uint64 { return mix(stream + uint64(i)*golden) }

func stride(g uint64) uint64 { return (((g >> 32) | (g << 32)) * golden) | 1 }

func word(g uint64, words uint32) uint32 {
	return uint32((uint64(uint32(g>>32)) * uint64(words)) >> 32)
}

func add(cells []atomic.Uint64, words uint32, k uint64, always bool) {
	g := mix(k ^ seed)
	d := stride(g)
	for p := uint32(0); p < probes; {
		w := word(g, words)
		bit := uint64(1) << (g & 63)
		if always || cells[w].Load()&bit == 0 {
			cells[w].Or(bit)
		}
		p++
		g += d
		d += uint64(p)
	}
}

func contains(cells []atomic.Uint64, words uint32, k uint64) bool {
	g := mix(k ^ seed)
	d := stride(g)
	all := uint64(1)
	for p := uint32(0); p < probes; {
		all &= cells[word(g, words)].Load() >> (g & 63)
		p++
		g += d
		d += uint64(p)
	}
	return all != 0
}

func plainAdd(storage []uint64, words uint32, k uint64) {
	g := mix(k ^ seed)
	d := stride(g)
	for p := uint32(0); p < probes; {
		storage[word(g, words)] |= 1 << (g & 63)
		p++
		g += d
		d += uint64(p)
	}
}

func main() {
	words := uint32((uint64(maxT)*keys*12 + 63) / 64)
	cells := make([]atomic.Uint64, words)
	plain := make([]uint64, words)
	var mu sync.Mutex
	only := ""
	if len(os.Args) > 1 {
		only = os.Args[1]
	}
	workloads := []string{"shared_add", "shared_add_skipping", "shared_mixed", "mutex_plain_add"}
	for _, name := range workloads {
		if only != "" && only != name {
			continue
		}
		for _, threads := range []int{1, 2, 4, 8, 12} {
			best := 0.0
			for s := 0; s < samples; s++ {
				for i := range cells {
					cells[i].Store(0)
				}
				clear(plain)
				var wg sync.WaitGroup
				start := make(chan struct{})
				for id := 0; id < threads; id++ {
					wg.Add(1)
					go func(id uint64) {
						defer wg.Done()
						<-start
						for i := uint32(0); i < keys; i++ {
							switch name {
							case "shared_add":
								add(cells, words, key(id, i), true)
							case "shared_add_skipping":
								add(cells, words, key(id, i), false)
							case "shared_mixed":
								add(cells, words, key(id, i), true)
								contains(cells, words, key(id, i))
								contains(cells, words, key(id, i/2))
								contains(cells, words, key(id+1000, i))
							default:
								mu.Lock()
								plainAdd(plain, words, key(id, i))
								mu.Unlock()
							}
						}
					}(uint64(id))
				}
				t0 := time.Now()
				close(start)
				wg.Wait()
				rate := float64(threads) * keys / time.Since(t0).Seconds()
				if rate > best {
					best = rate
				}
			}
			ones := uint64(0)
			if name != "mutex_plain_add" {
				for i := range cells {
					ones += uint64(bits.OnesCount64(cells[i].Load()))
				}
			}
			fmt.Printf("{\"backend\":\"go\",\"workload\":\"%s\",\"threads\":%d,\"keys_per_second\":%.0f,\"ones\":%d}\n", name, threads, best, ones)
		}
	}
}
