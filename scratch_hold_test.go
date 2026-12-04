package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/SCKelemen/oak/internal/childproc"
)

// A command makes a scratch path and the process that ends removes what
// was recorded, and no program, file or FIFO outside the process can hold
// either between two instructions. The test binary that stands in for oak
// (TestMain) can: it is told where the command is by the points of
// internal/childproc (TestPoint), and holds it at the one a test names in
// the environment (scratch_window_cli_test.go).
const (
	// scratchHoldEnv names the hold: "<kind> <nth> <pattern>", the kind of
	// hold, which of the paths of that pattern, counted from one, and the
	// pattern as the command gives it to childproc.
	scratchHoldEnv = "OAK_TEST_SCRATCH_HOLD"
	// scratchHeldEnv names a file that the command writes when it is
	// held, with the pattern or the path it is held at.
	scratchHeldEnv = "OAK_TEST_SCRATCH_HELD"
)

// The kinds of hold.
const (
	// holdMade holds the command for good where the path has been made:
	// the path exists, and the next instruction of the command has not
	// run.
	holdMade = "made"
	// holdMaking holds the command where it is about to make the path,
	// until the process, ending, has removed what it had recorded
	// (childproc.PointSwept). The sweep then waits for the command to go
	// on as far as it gets.
	holdMaking = "making"
	// holdResumed holds the command where the path has been made, until
	// the process has removed it with what else it had recorded. The
	// sweep then waits for the command to go on as far as it gets, from
	// the instruction after the making.
	holdResumed = "resumed"
)

// A scratchHold holds a command at one scratch path.
//
// A command that the sweep lets go has gone as far as it gets when it has
// made a path (childproc.PointMade) or failed to (childproc.PointUnmade),
// or when a call of its own into the package waits for the supervisor's
// lock (childproc.PointLocking), which the sweep holds to the exit: a
// command that returns makes such a call last of all.
type scratchHold struct {
	kind    string
	nth     int
	pattern string
	marker  string

	mu sync.Mutex
	// seen counts the paths of the pattern that reached the point of the
	// hold.
	seen int
	// held is set once the command is held for the sweep to let go, and
	// released once the sweep has.
	held, released bool
	release        chan struct{}
	went           chan struct{}
	wentOnce       sync.Once
}

// installScratchHold holds the command of this process where the
// environment says, if it says so. The variables are taken out of the
// environment: a command that starts oak again starts it without a hold.
func installScratchHold() {
	spec, marker := os.Getenv(scratchHoldEnv), os.Getenv(scratchHeldEnv)
	os.Unsetenv(scratchHoldEnv)
	os.Unsetenv(scratchHeldEnv)
	if spec == "" {
		return
	}
	fields := strings.SplitN(spec, " ", 3)
	nth := 0
	if len(fields) == 3 {
		nth, _ = strconv.Atoi(fields[1])
	}
	if nth < 1 || marker == "" || (fields[0] != holdMade && fields[0] != holdMaking && fields[0] != holdResumed) {
		fmt.Fprintf(os.Stderr, "%s=%q with %s=%q names no hold\n", scratchHoldEnv, spec, scratchHeldEnv, marker)
		os.Exit(2)
	}
	hold := &scratchHold{kind: fields[0], nth: nth, pattern: fields[2], marker: marker, release: make(chan struct{}), went: make(chan struct{})}
	childproc.TestPoint = hold.reached
}

// scratchNamed reports whether name is one that pattern gives a path, as
// os.MkdirTemp and os.CreateTemp read a pattern: the random part stands
// where the last star is, or at the end.
func scratchNamed(pattern, name string) bool {
	prefix, suffix := pattern, ""
	if star := strings.LastIndex(pattern, "*"); star >= 0 {
		prefix, suffix = pattern[:star], pattern[star+1:]
	}
	return len(name) > len(prefix)+len(suffix) && strings.HasPrefix(name, prefix) && strings.HasSuffix(name, suffix)
}

// scratchPattern reports whether a place that gives childproc the pattern
// given is one that pattern names: the same pattern, or, for a pattern that
// begins with a star, one that ends as it does (a place whose names begin
// with something of the run, such as a key).
func scratchPattern(pattern, given string) bool {
	return given == pattern || (strings.HasPrefix(pattern, "*") && strings.HasSuffix(given, pattern))
}

// reached is childproc.TestPoint.
func (h *scratchHold) reached(point, what string) {
	switch point {
	case childproc.PointSwept:
		h.mu.Lock()
		held := h.held && !h.released
		h.released = h.released || held
		h.mu.Unlock()
		if held {
			close(h.release)
			<-h.went
		}
		return
	}
	// The path of the hold: the nth of the pattern, where it is about to
	// be made or where it has been.
	mine := false
	if (h.kind == holdMaking && point == childproc.PointMaking && scratchPattern(h.pattern, what)) ||
		(h.kind != holdMaking && point == childproc.PointMade && scratchNamed(h.pattern, filepath.Base(what))) {
		h.mu.Lock()
		h.seen++
		mine = h.seen == h.nth
		h.held = h.held || (mine && h.kind != holdMade)
		h.mu.Unlock()
	}
	if !mine {
		if point != childproc.PointMaking {
			h.goneOn()
		}
		return
	}
	h.mark(what)
	if h.kind == holdMade {
		for {
			time.Sleep(time.Hour)
		}
	}
	<-h.release
}

// goneOn tells the sweep that the command it let go has gone as far as it
// gets.
func (h *scratchHold) goneOn() {
	h.mu.Lock()
	released := h.released
	h.mu.Unlock()
	if released {
		h.wentOnce.Do(func() { close(h.went) })
	}
}

// mark writes the file that tells the test the command is held.
func (h *scratchHold) mark(what string) {
	if err := os.WriteFile(h.marker+".part", []byte(what), 0o600); err == nil {
		_ = os.Rename(h.marker+".part", h.marker)
	}
}
