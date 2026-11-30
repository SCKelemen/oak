package testrunner

import (
	"encoding/binary"
	"io"
	"os/exec"
	"sync"
	"time"

	"github.com/SCKelemen/oak/internal/childproc"
)

// A residentWorker is one harness process in serve mode (nativeServe): it
// takes case records on its stdin and answers on its stdout, running each
// case in a fresh fork. A worker is used by one case at a time.
type residentWorker struct {
	cmd    *exec.Cmd
	stdin  io.WriteCloser
	stdout io.ReadCloser
	once   sync.Once
	launch processContext
	// reused marks a worker taken from the idle pool: one that served a
	// case before and may have died in between.
	reused bool
}

// kill ends the worker and any fork it has running: the workers run in
// their own process group so a timed-out case cannot outlive its worker.
// One signal to the group is not enough for that where the kernel misses a
// process that is being forked while it delivers the signal: a worker
// forks once per case, and the case forked at that moment lived on with no
// worker left to end it. childproc.Kill kills the group until nothing of
// it is alive, and only then collects the worker.
func (w *residentWorker) kill() {
	w.once.Do(func() {
		_ = childproc.Kill(w.cmd)
		_ = w.stdin.Close()
		_ = w.stdout.Close()
	})
}

// acquireWorker takes an idle worker or starts one. The runner's case
// goroutines call run concurrently, so the pool grows to their number and
// no further.
func (p *nativeProgram) acquireWorker() (*residentWorker, error) {
	p.mu.Lock()
	if n := len(p.idle); n > 0 {
		w := p.idle[n-1]
		p.idle = p.idle[:n-1]
		p.mu.Unlock()
		w.reused = true
		return w, nil
	}
	p.mu.Unlock()
	cmd := exec.Command(p.bin, "serve")
	cmd.Env = p.env
	cmd.SysProcAttr = processGroupAttr()
	cmd.Stderr = io.Discard
	stdin, err := cmd.StdinPipe()
	if err != nil {
		return nil, err
	}
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		return nil, err
	}
	launch := p.processTrace.command("worker", p.packageDir, cmd)
	// A worker is a child of the command like the C compiler: it ends
	// when the command does, however that comes about
	// (docs/spec/115-tooling.md section 1, "Signals").
	if err := childproc.Start(cmd); err != nil {
		return nil, err
	}
	w := &residentWorker{cmd: cmd, stdin: stdin, stdout: stdout, launch: launch}
	p.mu.Lock()
	p.workers[w] = true
	p.mu.Unlock()
	return w, nil
}

func (p *nativeProgram) releaseWorker(w *residentWorker) {
	p.mu.Lock()
	p.idle = append(p.idle, w)
	p.mu.Unlock()
}

func (p *nativeProgram) discardWorker(w *residentWorker) {
	p.mu.Lock()
	delete(p.workers, w)
	p.mu.Unlock()
	w.kill()
}

// close ends every worker; the runner calls it before removing the build
// directory.
func (p *nativeProgram) close() {
	p.mu.Lock()
	workers := make([]*residentWorker, 0, len(p.workers))
	for w := range p.workers {
		workers = append(workers, w)
	}
	p.workers = map[*residentWorker]bool{}
	p.idle = nil
	p.mu.Unlock()
	for _, w := range workers {
		w.kill()
	}
}

// residentRun is what one case's run through a worker produced. cpu is the
// processor time the forked case consumed, as the worker measured it;
// cpuKnown is false when the worker did not answer.
type residentRun struct {
	status   exitStatus
	output   string
	timedOut bool
	cpu      time.Duration
	cpuKnown bool
}

// deadlineGrace is how long a worker has, after the case deadline, to kill
// its fork and report how the case ended before the runner kills the whole
// process group. It is part of the deadline, not of the case's budget: no
// outcome other than a timeout comes out of it.
func deadlineGrace(timeout time.Duration) time.Duration {
	return min(timeout, time.Second)
}

// runResident runs one case through a worker: the record on its stdin, the
// wait status, the child's output and its processor time in the reply. At
// the case timeout the runner closes the worker's stdin, on which the
// worker kills its fork and still replies; a worker that does not answer
// within deadlineGrace is killed with its process group. Either way the
// case is a timeout, exactly as a killed per-case process is, and the
// worker is not used again.
func (p *nativeProgram) runResident(index int, input []byte, reportPath string, starve bool) residentRun {
	ran, retry := p.runResidentOnce(index, input, reportPath, starve)
	if retry {
		// The pooled worker failed the exchange before the case ran (its
		// pipes were gone: the process died between cases, or a kill
		// reached it). A fresh worker runs the case once more; a second
		// failure is the case's outcome.
		ran, _ = p.runResidentOnce(index, input, reportPath, starve)
	}
	return ran
}

// runResidentOnce is one exchange with one worker; retry asks for the case
// to be run again on a fresh worker.
func (p *nativeProgram) runResidentOnce(index int, input []byte, reportPath string, starve bool) (ran residentRun, retry bool) {
	w, err := p.acquireWorker()
	if err != nil {
		return residentRun{status: exitStatus{err: err}}, false
	}
	record := make([]byte, 12, 12+len(reportPath)+len(input))
	binary.LittleEndian.PutUint32(record[0:], uint32(index))
	binary.LittleEndian.PutUint32(record[4:], uint32(len(reportPath)))
	binary.LittleEndian.PutUint32(record[8:], uint32(len(input)))
	record = append(append(record, reportPath...), input...)
	p.traceCase("fork", w.launch, index, reportPath, len(input), w.cmd.Process.Pid)
	if starve {
		// Stopped before it is handed the case, the worker never forks it.
		stopProcess(w.cmd)
	}
	// The watchdog: at the deadline the worker is told to kill its fork
	// (the end of its stdin), and after the grace period the group dies.
	var deadline struct {
		sync.Mutex
		done, fired bool
		reaper      *time.Timer
	}
	watchdog := time.AfterFunc(p.timeout, func() {
		deadline.Lock()
		defer deadline.Unlock()
		if deadline.done {
			return
		}
		deadline.fired = true
		_ = w.stdin.Close()
		deadline.reaper = time.AfterFunc(deadlineGrace(p.timeout), w.kill)
	})
	var reply [24]byte
	var out []byte
	if _, err = w.stdin.Write(record); err == nil {
		if _, err = io.ReadFull(w.stdout, reply[:]); err == nil {
			if length := binary.LittleEndian.Uint32(reply[8:]); length <= outputLimit {
				out = make([]byte, length)
				_, err = io.ReadFull(w.stdout, out)
			} else {
				err = io.ErrUnexpectedEOF
			}
		}
	}
	deadline.Lock()
	deadline.done = true
	fired, reaper := deadline.fired, deadline.reaper
	deadline.Unlock()
	watchdog.Stop()
	if reaper != nil {
		reaper.Stop()
	}
	cpu := time.Duration(binary.LittleEndian.Uint64(reply[16:])) * time.Microsecond
	if fired {
		// The deadline passed: the worker's fork is dead or about to be,
		// and the worker has no stdin left to serve another case from.
		p.discardWorker(w)
		return residentRun{status: exitStatus{err: err}, output: string(out), timedOut: true, cpu: cpu, cpuKnown: err == nil}, false
	}
	if err != nil {
		p.discardWorker(w)
		// An exchange that produced no reply on a reused worker is the
		// worker's failure, not the case's.
		return residentRun{status: exitStatus{err: err}, output: string(out)}, w.reused && len(out) == 0
	}
	p.releaseWorker(w)
	flags := binary.LittleEndian.Uint32(reply[12:])
	output := string(out)
	if flags&1 != 0 {
		output += "\n[output truncated]"
	}
	ran = residentRun{output: output, cpu: cpu, cpuKnown: true}
	value := int(binary.LittleEndian.Uint32(reply[4:]))
	if binary.LittleEndian.Uint32(reply[0:]) == 1 {
		ran.status = exitStatus{ran: true, signal: signalNumber(value), core: flags&2 != 0}
	} else {
		ran.status = exitStatus{ran: true, exited: true, code: value}
	}
	return ran, false
}
