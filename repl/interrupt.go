package repl

import (
	"errors"
	"os"
	"syscall"
)

// Signals (docs/spec/115-tooling.md section 1, "The session"). A session
// that is not interactive ends on SIGINT, SIGTERM or SIGHUP as every
// command does, with 128 plus the signal's number. An interactive session
// ends that way on SIGTERM and SIGHUP, with the terminal put back. Its
// interrupt key is not the end of it:
//
//   - at a prompt the terminal is in raw mode, the key is read as a key,
//     and the editor drops the input typed so far (editor.go);
//   - while an input is being checked and evaluated the key is SIGINT, and
//     the evaluation is asked to stop (Session.Interrupt): the session
//     says `interrupted` and prompts again;
//   - a second SIGINT before the first has stopped anything ends the
//     session with 130, as a second signal hurries every other command.

// ErrInterrupted is what Submit returns for an input whose evaluation an
// interrupt stopped.
var ErrInterrupted = errors.New("interrupted")

// watch acts on the signals delivered to the session until done is closed.
func (c *console) watch(signals <-chan os.Signal, done <-chan struct{}) {
	for {
		select {
		case <-done:
			return
		case sig := <-signals:
			c.signaled(sig)
		}
	}
}

// signaled acts on one signal.
func (c *console) signaled(sig os.Signal) {
	if sig != os.Interrupt || !c.interactive {
		c.end(sig)
		return
	}
	// Decided under the lock that setBusy takes, so that an interrupt is
	// never taken for an input other than the one that was running. At a
	// prompt there is nothing to stop: the interrupt key is a key there,
	// and a SIGINT from elsewhere is ignored.
	c.mu.Lock()
	second := c.busy && c.session.control.Interrupted()
	if c.busy && !second {
		c.session.Interrupt()
	}
	c.mu.Unlock()
	if second {
		c.end(sig)
	}
}

// end ends the process as the signal would have: the terminal as it was
// found, and the status a shell reports for a command the signal killed.
func (c *console) end(sig os.Signal) {
	c.mu.Lock()
	restore := c.restore
	c.mu.Unlock()
	if restore != nil {
		restore()
	}
	status := 1
	if number, isNumber := sig.(syscall.Signal); isNumber {
		status = 128 + int(number)
	}
	c.exit(status)
}

// terminalRaw records how to put the terminal back while it is in raw
// mode; nil records that it has been put back.
func (c *console) terminalRaw(restore func()) {
	c.mu.Lock()
	c.restore = restore
	c.mu.Unlock()
}

// setBusy records whether an input is being checked and evaluated. An
// interrupt is for the input that was running when it came: the next one
// starts without it.
func (c *console) setBusy(busy bool) {
	c.mu.Lock()
	c.session.control.Begin()
	c.busy = busy
	c.mu.Unlock()
}
