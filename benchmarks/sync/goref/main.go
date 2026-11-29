// The Go reference for the sync benchmark (benchmarks/sync/README.md): the
// same loop shapes over sync.Mutex, sync.RWMutex and a counting semaphore,
// timed the same way. The semaphore is a buffered channel of the permits —
// the standard library's own idiom — and, beside it, a weighted semaphore
// in the shape of golang.org/x/sync/semaphore written here over sync.Mutex
// and channels, since the harness takes no module dependency.
package main

import (
	"container/list"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"sync"
	"sync/atomic"
	"time"
)

type result struct {
	Bench   string  `json:"bench"`
	Impl    string  `json:"impl"`
	Threads int     `json:"threads"`
	Work    int     `json:"work"`
	Ops     int     `json:"ops"`
	NsPerOp float64 `json:"ns_per_op"`
}

var (
	ops        = flag.Int("ops", 2000000, "operations per run, split across the goroutines")
	work       = flag.Int("work", 0, "xorshift rounds outside the lock per operation")
	permits    = flag.Int("permits", 2, "semaphore permits")
	writeEvery = flag.Int("write-every", 64, "one write per this many reader-writer operations")
	only       = flag.String("only", "", "run one family: mutex, sem or rw")
)

// slot is one goroutine's private state on its own cache lines.
type slot struct {
	state  uint64
	result uint32
	_      [116]byte
}

func think(s *slot, rounds int) {
	x := s.state
	for i := 0; i < rounds; i++ {
		x ^= x << 13
		x ^= x >> 7
		x ^= x << 17
	}
	s.state = x
}

// run times t goroutines of body, each doing ops/t operations, released
// together, and returns the wall time per operation.
func run(t int, body func(s *slot, n int)) (float64, []slot) {
	per := *ops / t
	slots := make([]slot, t)
	var ready, done sync.WaitGroup
	gate := make(chan struct{})
	for i := range slots {
		slots[i].state = 0x9e3779b97f4a7c15 * uint64(i+1)
		ready.Add(1)
		done.Add(1)
		go func(s *slot) {
			defer done.Done()
			ready.Done()
			<-gate
			body(s, per)
		}(&slots[i])
	}
	ready.Wait()
	start := time.Now()
	close(gate)
	done.Wait()
	return float64(time.Since(start).Nanoseconds()) / float64(per*t), slots
}

func emit(bench, impl string, t int, ns float64) {
	line, _ := json.Marshal(result{bench, impl, t, *work, (*ops / t) * t, ns})
	fmt.Println(string(line))
}

func fail(what string, t int) {
	fmt.Fprintf(os.Stderr, "%s failed its check at %d goroutines\n", what, t)
	os.Exit(1)
}

// weighted is golang.org/x/sync/semaphore.Weighted reduced to Acquire and
// Release: a mutex, a count and a FIFO of waiters each woken by closing its
// channel.
type weighted struct {
	size    int64
	cur     int64
	mu      sync.Mutex
	waiters list.List
}

type waiter struct {
	n     int64
	ready chan struct{}
}

func (s *weighted) acquire(n int64) {
	s.mu.Lock()
	if s.size-s.cur >= n && s.waiters.Len() == 0 {
		s.cur += n
		s.mu.Unlock()
		return
	}
	w := waiter{n: n, ready: make(chan struct{})}
	s.waiters.PushBack(w)
	s.mu.Unlock()
	<-w.ready
}

func (s *weighted) release(n int64) {
	s.mu.Lock()
	s.cur -= n
	for {
		next := s.waiters.Front()
		if next == nil {
			break
		}
		w := next.Value.(waiter)
		if s.size-s.cur < w.n {
			break
		}
		s.cur += w.n
		s.waiters.Remove(next)
		close(w.ready)
	}
	s.mu.Unlock()
}

func main() {
	flag.Parse()
	for _, t := range []int{1, 2, 4, 8, 12, 16, 32} {
		if *only == "" || *only == "mutex" {
			var mu sync.Mutex
			var total uint64
			ns, _ := run(t, func(s *slot, n int) {
				for i := 0; i < n; i++ {
					mu.Lock()
					total++
					mu.Unlock()
					think(s, *work)
				}
			})
			if total != uint64((*ops/t)*t) {
				fail("sync.Mutex", t)
			}
			emit("mutex", "go_sync_mutex", t, ns)
		}
		if *only == "" || *only == "sem" {
			sem := make(chan struct{}, *permits)
			var held atomic.Int32
			ns, slots := run(t, func(s *slot, n int) {
				for i := 0; i < n; i++ {
					sem <- struct{}{}
					if held.Add(1) > int32(*permits) {
						s.result++
					}
					held.Add(-1)
					<-sem
					think(s, *work)
				}
			})
			for i := range slots {
				if slots[i].result != 0 {
					fail("channel semaphore", t)
				}
			}
			emit("semaphore", "go_chan_semaphore", t, ns)

			w := &weighted{size: int64(*permits)}
			held.Store(0)
			ns, slots = run(t, func(s *slot, n int) {
				for i := 0; i < n; i++ {
					w.acquire(1)
					if held.Add(1) > int32(*permits) {
						s.result++
					}
					held.Add(-1)
					w.release(1)
					think(s, *work)
				}
			})
			for i := range slots {
				if slots[i].result != 0 {
					fail("weighted semaphore", t)
				}
			}
			emit("semaphore", "go_weighted_semaphore", t, ns)
		}
		if *only == "" || *only == "rw" {
			for _, shape := range []struct {
				name  string
				every int
			}{{"rw_read", 0}, {"rw_mixed", *writeEvery}} {
				var mu sync.RWMutex
				var pair [2]uint64
				ns, slots := run(t, func(s *slot, n int) {
					for i := 0; i < n; i++ {
						if shape.every != 0 && i%shape.every == 0 {
							mu.Lock()
							pair[0]++
							pair[1]++
							mu.Unlock()
						} else {
							mu.RLock()
							if pair[0] != pair[1] {
								s.result++
							}
							mu.RUnlock()
						}
						think(s, *work)
					}
				})
				for i := range slots {
					if slots[i].result != 0 {
						fail("sync.RWMutex "+shape.name, t)
					}
				}
				if pair[0] != pair[1] {
					fail("sync.RWMutex "+shape.name, t)
				}
				emit(shape.name, "go_sync_rwmutex", t, ns)
			}
		}
	}
}
