package main

import (
	"fmt"
	"os"
	"os/signal"
	"strconv"
	"strings"
	"syscall"
)

// A command is started with the signal dispositions of whatever started
// it: a shell without job control starts a command of the background
// ignoring SIGINT and SIGQUIT, and nohup starts its command ignoring SIGHUP
// (docs/spec/115-tooling.md section 1, "Signals"). A test that says what
// a command does with a signal it was started ignoring has to start it
// that way, and for the command alone: the test process keeps what it was
// started with, and so does every other command it starts.
//
// So the process that stands in for oak gives itself the dispositions
// that startSignalsEnv asks for and then puts its own image in its place
// again, as the child of a shell does before it becomes the command. A
// signal that is ignored when an image is replaced is ignored in the new
// one, and a signal that is caught goes back to its default. The image
// that follows was started with those dispositions and knows nothing of
// how it came by them, which is what the oak command knows.

// startSignalsEnv names, in the environment of a process that stands in
// for oak, the signals the command is started ignoring and those it is
// started with at their default, by number: "ignore=2 default=1,3,15". A
// signal it does not name is as the test process has it.
const startSignalsEnv = "OAK_TEST_START_SIGNALS"

// standsInEnv, set in the environment of a process of the test binary,
// makes it the oak command whatever its command line is: with no
// argument the session, with a file the single-file mode, with `help`
// the help.
const standsInEnv = "OAK_TEST_STANDS_IN_FOR_OAK"

// startWithSignals gives the process the dispositions startSignalsEnv
// asks for and replaces its image with itself. It returns only when the
// environment asks for nothing.
func startWithSignals() {
	spec := os.Getenv(startSignalsEnv)
	if spec == "" {
		return
	}
	fail := func(format string, args ...any) {
		fmt.Fprintf(os.Stderr, "%s=%q: %s\n", startSignalsEnv, spec, fmt.Sprintf(format, args...))
		os.Exit(2)
	}
	var caught []os.Signal
	for _, part := range strings.Fields(spec) {
		how, list, _ := strings.Cut(part, "=")
		for _, text := range strings.Split(list, ",") {
			number, err := strconv.Atoi(text)
			if err != nil {
				fail("%q is not a signal's number", text)
			}
			switch sig := syscall.Signal(number); how {
			case "ignore":
				signal.Ignore(sig)
			case "default":
				// The runtime leaves SIGINT and SIGHUP ignored in a
				// process that was started ignoring them, and such a
				// signal would be ignored in the next image as well.
				// A signal that is caught is not.
				caught = append(caught, sig)
			default:
				fail("%q is neither ignore nor default", how)
			}
		}
	}
	if len(caught) != 0 {
		signal.Notify(make(chan os.Signal, 1), caught...)
	}
	if err := os.Unsetenv(startSignalsEnv); err != nil {
		fail("%v", err)
	}
	executable, err := os.Executable()
	if err != nil {
		fail("%v", err)
	}
	fail("%v", syscall.Exec(executable, os.Args, os.Environ()))
}
