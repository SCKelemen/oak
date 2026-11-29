package main

import (
	"bytes"
	"io"
	"sync"

	"github.com/SCKelemen/oak/toolchain"
)

// sanitizerWatch passes a sanitized program's standard error through and
// notes the first sanitizer report in it (toolchain.ReportedBy), so oak run
// can name the runtime that stopped the program (docs/spec/115-tooling.md
// section 1a). It holds at most one unfinished line.
type sanitizerWatch struct {
	out     io.Writer
	mu      sync.Mutex
	partial []byte
	name    string
}

func (w *sanitizerWatch) Write(p []byte) (int, error) {
	n, err := w.out.Write(p)
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.name == "" {
		w.partial = append(w.partial, p[:n]...)
		for {
			end := bytes.IndexByte(w.partial, '\n')
			if end < 0 {
				break
			}
			if name, ok := toolchain.ReportedBy(string(w.partial[:end])); ok {
				w.name = name
				w.partial = nil
				break
			}
			w.partial = w.partial[end+1:]
		}
		if len(w.partial) > 4096 {
			w.partial = w.partial[len(w.partial)-4096:]
		}
	}
	return n, err
}

// reported names the runtime of the first report, checking an unfinished
// last line too, or returns "".
func (w *sanitizerWatch) reported() string {
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.name == "" && len(w.partial) > 0 {
		if name, ok := toolchain.ReportedBy(string(w.partial)); ok {
			w.name = name
		}
	}
	return w.name
}
