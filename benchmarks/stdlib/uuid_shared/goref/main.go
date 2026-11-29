// The Go twin of the shared version 7 generator benchmark: the same word in
// an atomic.Uint64 advanced by CompareAndSwap, goroutines for threads, a
// per-goroutine xoshiro for the random bits, and the same two reference
// points (one generator under a mutex, one generator per goroutine).
package main

import (
	"encoding/binary"
	"fmt"
	"math/bits"
	"os"
	"sync"
	"sync/atomic"
	"time"
)

const (
	values  = 2000000
	samples = 5
	now     = 1700000000000
)

type xoshiro struct{ s [4]uint64 }

func seed(v uint64) *xoshiro {
	x := &xoshiro{}
	for i := range x.s {
		z := v + uint64(i+1)*0x9e3779b97f4a7c15
		z = (z ^ z>>30) * 0xbf58476d1ce4e5b9
		z = (z ^ z>>27) * 0x94d049bb133111eb
		x.s[i] = z ^ z>>31
	}
	return x
}

func (x *xoshiro) next() uint64 {
	result := bits.RotateLeft64(x.s[1]*5, 7) * 9
	t := x.s[1] << 17
	x.s[2] ^= x.s[0]
	x.s[3] ^= x.s[1]
	x.s[1] ^= x.s[2]
	x.s[0] ^= x.s[3]
	x.s[2] ^= t
	x.s[3] = bits.RotateLeft64(x.s[3], 45)
	return result
}

// The shared word sits alone on a 128-byte line.
type paddedWord struct {
	_    [128]byte
	word atomic.Uint64
	_    [120]byte
}

var shared paddedWord

func sharedV7(clock, random uint64, out *[16]byte) {
	var next uint64
	for {
		seen := shared.word.Load()
		next = seen + 1
		if clock<<16 > seen {
			next = clock << 16
		}
		if shared.word.CompareAndSwap(seen, next) {
			break
		}
	}
	counter := next & 0xffff
	binary.BigEndian.PutUint64(out[0:], next>>16<<16|0x7000|counter>>4)
	binary.BigEndian.PutUint64(out[8:], 1<<63|(counter&15)<<58|random&(1<<58-1))
}

type monotonic struct{ millis, counter uint64 }

func (g *monotonic) next(clock uint64, x *xoshiro, out *[16]byte) {
	draw, tail := x.next(), x.next()>>32
	switch {
	case clock > g.millis:
		g.millis, g.counter = clock, draw&(1<<41-1)
	case g.counter < 1<<42-1:
		g.counter++
	default:
		g.millis, g.counter = g.millis+1, draw&(1<<41-1)
	}
	binary.BigEndian.PutUint64(out[0:], g.millis<<16|0x7000|g.counter>>30)
	binary.BigEndian.PutUint64(out[8:], 1<<63|(g.counter&(1<<30-1))<<32|tail)
}

var (
	lock        sync.Mutex
	lockedGen   monotonic
	lockedState *xoshiro
)

func sample(workload string, threads int) float64 {
	shared.word.Store(0)
	lockedGen, lockedState = monotonic{}, seed(1)
	var wg sync.WaitGroup
	start := make(chan struct{})
	for id := 0; id < threads; id++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			x := seed(uint64(id + 1))
			var out [16]byte
			var own monotonic
			var acc uint64
			<-start
			for i := 0; i < values; i++ {
				switch workload {
				case "shared_v7":
					sharedV7(now, x.next(), &out)
				case "mutex_v7_monotonic":
					lock.Lock()
					lockedGen.next(now, lockedState, &out)
					lock.Unlock()
				default:
					own.next(now, x, &out)
				}
				acc ^= uint64(out[7]) ^ uint64(out[15])<<8
			}
			_ = acc
		}(id)
	}
	t0 := time.Now()
	close(start)
	wg.Wait()
	elapsed := time.Since(t0)
	if workload == "shared_v7" && shared.word.Load() != now<<16+uint64(threads)*values-1 {
		fmt.Fprintln(os.Stderr, "shared generator word is wrong")
		os.Exit(1)
	}
	return float64(threads) * values / elapsed.Seconds()
}

func main() {
	for _, workload := range []string{"shared_v7", "mutex_v7_monotonic", "owned_v7_monotonic"} {
		if len(os.Args) > 1 && os.Args[1] != workload {
			continue
		}
		for _, threads := range []int{1, 2, 4, 8, 12} {
			best := 0.0
			for s := 0; s < samples; s++ {
				if rate := sample(workload, threads); rate > best {
					best = rate
				}
			}
			fmt.Printf("{\"backend\":\"go\",\"workload\":\"%s\",\"threads\":%d,\"values_per_second\":%.0f}\n", workload, threads, best)
		}
	}
}
