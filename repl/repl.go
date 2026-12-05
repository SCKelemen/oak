package repl

import (
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"sync"

	"golang.org/x/term"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/outpath"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/object"
)

const PROMPT = "🌳> "
const CONTINUATION_PROMPT = "  > "

// Options is what a session runs on (docs/spec/115-tooling.md section 1,
// "The session").
type Options struct {
	// In is the session's input. A terminal makes the session interactive:
	// lines are edited, and the interrupt key drops the line being typed.
	// Anything else is read a line at a time.
	In io.Reader
	// Out receives the prompts, the values and what the directives print.
	Out io.Writer
	// Err receives every error: an input that does not parse, check or
	// evaluate, and a directive that is misused.
	Err io.Writer
	// Signals delivers the process's interrupt, termination and hangup
	// signals to the session; nil delivers none.
	Signals <-chan os.Signal
	// Exit ends the process with a status when a signal ends the session;
	// nil is os.Exit.
	Exit func(status int)
}

// Interactive reports whether a session reading in is interactive: in is a
// terminal.
func Interactive(in io.Reader) bool {
	file, isFile := in.(*os.File)
	return isFile && term.IsTerminal(int(file.Fd()))
}

// Run runs a session until its input ends or `:exit`, and returns its exit
// status: 0, or 1 when the session was not interactive and an input failed.
// An interactive session has shown each error to the person who made it and
// ends with 0.
func Run(opts Options) int {
	moduleDir, err := os.Getwd()
	if err != nil {
		moduleDir = "."
	}
	c := &console{session: NewSession(moduleDir), out: opts.Out, err: opts.Err, exit: opts.Exit}
	if c.exit == nil {
		c.exit = os.Exit
	}
	if file, isFile := opts.In.(*os.File); isFile && Interactive(opts.In) {
		c.interactive = true
		c.source = newTerminalSource(file, opts.Out, NewHistory(), c.terminalRaw)
	} else {
		c.source = newPipeSource(opts.In, opts.Out)
	}
	if opts.Signals != nil {
		done := make(chan struct{})
		defer close(done)
		go c.watch(opts.Signals, done)
	}
	return c.run()
}

// console is one running session: where it reads, where it writes, and
// what a signal has to know about it.
type console struct {
	session     *Session
	out, err    io.Writer
	source      lineSource
	interactive bool
	// failed records that an input was an error.
	failed bool
	// ended records that the input has ended.
	ended bool

	exit func(status int)
	// mu guards what the signal watcher reads (interrupt.go).
	mu sync.Mutex
	// busy is set while an input is being checked and evaluated.
	busy bool
	// restore puts the terminal back while it is in raw mode.
	restore func()
}

func (c *console) run() int {
	for {
		input, err := c.readInput()
		var tooLong *lineTooLongError
		switch {
		case err == io.EOF:
			fmt.Fprint(c.out, "\nGoodbye!\n")
			return c.status()
		case errors.Is(err, errInterrupted):
			continue
		case errors.As(err, &tooLong):
			c.fail(err.Error())
			continue
		case err != nil:
			c.fail("reading the input: " + err.Error())
			return c.status()
		}
		if strings.TrimSpace(input) == "" {
			continue
		}
		if c.execute(input) {
			return c.status()
		}
	}
}

// status is the session's exit status so far.
func (c *console) status() int {
	if c.failed && !c.interactive {
		return 1
	}
	return 0
}

// fail writes an error where errors go and records that an input failed.
func (c *console) fail(message string) {
	c.failed = true
	io.WriteString(c.err, strings.TrimRight(message, "\n")+"\n")
}

// failWith reports the error of a check or an evaluation: its first line,
// and the diagnostics below it indented.
func (c *console) failWith(err error) {
	c.fail(strings.ReplaceAll(strings.TrimSpace(err.Error()), "\n", "\n\t"))
}

// readInput reads the lines of one input. A line that ends in a backslash
// continues on the next, and so does a line that stops inside a
// construct (parseInput): a block that is still open, an operator without
// its operand. The interrupt key drops the lines read so far.
func (c *console) readInput() (string, error) {
	if c.ended {
		return "", io.EOF
	}
	var input strings.Builder
	lines := 0
	joined := false // the line before ended in a backslash
	for {
		prompt := PROMPT
		if lines > 0 {
			prompt = CONTINUATION_PROMPT
		}
		line, err := c.source.readLine(prompt)
		if err == io.EOF {
			c.ended = true
			if lines == 0 {
				return "", io.EOF
			}
			// The input ended inside an input. What was read is checked as
			// it stands, and the error says what it lacks.
			return input.String(), nil
		}
		if err != nil {
			return "", err
		}
		continues := hasLineContinuation(line)
		if continues {
			line = removeLineContinuation(line)
		}
		switch {
		case lines == 0:
			input.WriteString(line)
		case joined:
			input.WriteString(" ")
			input.WriteString(strings.TrimLeft(line, " \t"))
		default:
			input.WriteString("\n")
			input.WriteString(line)
		}
		lines++
		joined = continues
		if continues {
			continue
		}
		current := input.String()
		// A directive is complete once its parentheses balance; its
		// arguments are handled as text (see :typeof below).
		if strings.HasPrefix(strings.TrimSpace(current), ":") {
			if strings.Count(current, "(") <= strings.Count(current, ")") {
				return current, nil
			}
			continue
		}
		if _, _, incomplete := parseInput(current); !incomplete {
			return current, nil
		}
	}
}

// hasLineContinuation checks if a line ends with backslash (\) indicating continuation
func hasLineContinuation(line string) bool {
	trimmed := strings.TrimRight(line, " \t")
	return strings.HasSuffix(trimmed, "\\")
}

// removeLineContinuation removes trailing backslash and whitespace from a line
func removeLineContinuation(line string) string {
	trimmed := strings.TrimRight(line, " \t")
	if strings.HasSuffix(trimmed, "\\") {
		return strings.TrimRight(trimmed[:len(trimmed)-1], " \t")
	}
	return line
}

// execute handles one input: a directive, or Oak source for the session.
// It reports whether the input ended the session.
func (c *console) execute(input string) (exit bool) {
	c.setBusy(true)
	defer c.setBusy(false)
	out := c.out
	session := c.session
	trimmed := strings.TrimSpace(input)

	// :typeof takes an arbitrary expression; resolve it against the
	// session textually before the directive parser sees it.
	if strings.HasPrefix(trimmed, ":typeof(") && strings.HasSuffix(trimmed, ")") {
		c.typeOf(strings.TrimSuffix(strings.TrimPrefix(trimmed, ":typeof("), ")"))
		return false
	}

	// :lean <file.lean> writes the session's obligations as Lean theorem
	// statements over the models in spec/lean (Oak.Loops, Oak.Discipline,
	// Oak.Regions) for the programmer to prove there; `-` prints them.
	if target, isLean := strings.CutPrefix(trimmed, ":lean "); isLean && strings.TrimSpace(target) != "" {
		target = strings.TrimSpace(target)
		text, err := session.LeanObligations()
		if err != nil {
			c.failWith(err)
			return false
		}
		// The statements are not written over a file the session read
		// (internal/outpath; docs/spec/115-tooling.md section 1b): a
		// source of a package it imports, a manifest above it.
		refuses := func(written outpath.Output) bool {
			read := &outpath.Inputs{}
			if inputs, err := session.compilation(session.Source()).BuildInputs(); err == nil {
				for _, file := range inputs.Files {
					kind := outpath.Source
					if filepath.Base(file) == modules.ManifestFile {
						kind = outpath.Manifest
					}
					read.Add(kind, file)
				}
			}
			if err := read.Check(written); err != nil {
				c.fail(err.Error())
				return true
			}
			return false
		}
		// :lean check [file] elaborates the statements with the
		// repository's Lean toolchain and reports each theorem's verdict.
		if file, isCheck := strings.CutPrefix(target, "check"); isCheck && (file == "" || strings.HasPrefix(file, " ")) {
			file = strings.TrimSpace(file)
			written := outpath.Flag(":lean check", file)
			if file == "" {
				file = "oak_session_obligations.lean"
				written = outpath.Default(file)
			}
			if refuses(written) {
				return false
			}
			report, err := session.LeanCheck(text, file)
			if err != nil {
				c.fail(err.Error())
				return false
			}
			fmt.Fprint(out, report.String())
			return false
		}
		if target == "-" {
			fmt.Fprint(out, text)
			return false
		}
		if refuses(outpath.Flag(":lean", target)) {
			return false
		}
		if err := os.WriteFile(target, []byte(text), 0o644); err != nil {
			c.fail(err.Error())
			return false
		}
		fmt.Fprintf(out, "wrote %s; import it from spec/lean and `lake build` to check the statements, open propositions supply no proof; prove them separately or refute and correct their scope\n", target)
		return false
	}

	// Parse and evaluate. Only this parser reads directives
	// (parser.NewREPL); the session compiles everything else as Oak
	// source. An input that does not parse is one error, and the next line
	// starts a new input.
	program, syntax, _ := parseInput(input)
	if len(syntax) != 0 {
		c.failWith(syntaxErrors(syntax))
		return false
	}
	if len(program.Statements) > 0 {
		if directive, isDirective := program.Statements[0].(*ast.REPLCommand); isDirective {
			return c.directive(directive, trimmed)
		}
	}

	// Every input goes through the compiler pipeline (module loader,
	// type/borrow/discipline gates) and expressions are evaluated over
	// the elaborated program (repl/session.go).
	outcome, err := session.Submit(input)
	switch {
	case errors.Is(err, ErrInterrupted):
		// The terminal has echoed the key without ending its line.
		if c.interactive {
			io.WriteString(c.err, "\n")
		}
		c.fail("interrupted")
	case err != nil:
		c.failWith(err)
	case outcome.Value != nil && outcome.Value.Type() != object.NULL_OBJ:
		io.WriteString(out, outcome.Text+"\n")
	case outcome.Committed && outcome.Type != nil:
		fmt.Fprintf(out, ": %s\n", modules.DemangleText(outcome.Type.String()))
	}
	return false
}

// typeOf prints the type of an expression of the session.
func (c *console) typeOf(text string) {
	exprType, err := c.session.TypeOf(text)
	switch {
	case err != nil:
		c.fail("Type errors:\n  " + strings.ReplaceAll(err.Error(), "\n", "\n  "))
	case exprType != nil:
		fmt.Fprintf(c.out, "%s\n", modules.DemangleText(exprType.String()))
	default:
		c.fail("unknown type")
	}
}

// directive acts on a REPL directive and reports whether it ended the
// session. input is the directive's text.
func (c *console) directive(directive *ast.REPLCommand, input string) (exit bool) {
	out := c.out
	session := c.session
	switch directive.Name {
	case "exit", "quit":
		fmt.Fprintf(out, "Goodbye!\n")
		return true
	case "help":
		fmt.Fprintf(out, "Oak REPL Commands:\n")
		fmt.Fprintf(out, "  :exit, :quit     - Exit the REPL\n")
		fmt.Fprintf(out, "  :help            - Show this help message\n")
		fmt.Fprintf(out, "  :clear           - Clear the screen\n")
		fmt.Fprintf(out, "  :reset           - Reset the environment\n")
		fmt.Fprintf(out, "  :typeof(expr)    - Show the type of an expression\n")
		fmt.Fprintf(out, "  :ptrsize(size)   - Set size of ptr/uptr (32 or 64)\n")
		fmt.Fprintf(out, "  :ptrsize()       - Print current ptr/uptr size\n")
		fmt.Fprintf(out, "  :intsize(size)   - Set size of int/uint (32 or 64)\n")
		fmt.Fprintf(out, "  :intsize()       - Print current int/uint size\n")
		fmt.Fprintf(out, "  :obligations     - List the recorded assumptions the checker could not discharge\n")
		fmt.Fprintf(out, "  :strict          - Toggle the strict profile (assumptions reject)\n")
		fmt.Fprintf(out, "  :lean            - Name the Lean law governing each recorded assumption\n")
		fmt.Fprintf(out, "  :lean <file>     - Write the recorded assumptions as Lean theorem statements (- for stdout)\n")
		fmt.Fprintf(out, "  :lean check [f]  - Write the statements and elaborate them with lake; report each theorem's verdict\n")
		fmt.Fprintf(out, "\n")
		fmt.Fprintf(out, "Inputs are checked by the full compiler pipeline. Imports resolve through\n")
		fmt.Fprintf(out, "the module (oak.mod) enclosing the working directory: import(\"...\"), pub,\n")
		fmt.Fprintf(out, "sealed imports and derive work as in a build. Submit imports and\n")
		fmt.Fprintf(out, "declarations as separate inputs; an expression may follow declarations.\n")
		fmt.Fprintf(out, "\n")
		fmt.Fprintf(out, "Multiline input: End a line with \\ to continue on the next line\n")
		fmt.Fprintf(out, "  Example: Color: type = \\\n")
		fmt.Fprintf(out, "            | Red | Green | Blue\n")
		fmt.Fprintf(out, "A line that stops inside a block or after an operator continues too.\n")
		fmt.Fprintf(out, "\n")
		fmt.Fprintf(out, "Ctrl-C drops the input being typed, or stops the evaluation in progress.\n")
		fmt.Fprintf(out, "Ctrl-D on an empty line, :exit and :quit leave.\n")
	case "clear":
		fmt.Fprintf(out, "\033[2J\033[H")
	case "obligations":
		open, err := session.Obligations()
		if err != nil {
			c.failWith(err)
			return false
		}
		if len(open) == 0 {
			fmt.Fprintf(out, "no recorded assumptions: every check in the session is discharged statically or trapped at runtime\n")
			return false
		}
		for _, d := range open {
			fmt.Fprintf(out, "%s\n", d.Rendered(modules.DemangleText))
		}
		fmt.Fprintf(out, "%d recorded assumption(s); :strict rejects them, Lean (spec/lean) is where they are proved\n", len(open))
	case "lean":
		open, err := session.Obligations()
		if err != nil {
			c.failWith(err)
			return false
		}
		if len(open) == 0 {
			fmt.Fprintf(out, "nothing to prove: no recorded assumptions in the session\n")
			return false
		}
		for _, d := range open {
			law, known := LawFor(d.Code)
			if !known {
				fmt.Fprintf(out, "%s: no formal model governs this code yet (docs/spec/STATUS.md)\n", d.Code)
				continue
			}
			fmt.Fprintf(out, "%s at %s:%d\n  law: %s — %s\n  discharge: %s\n", d.Code, d.File, d.Range.Start.Line+1, law.Module, law.Statement, law.Discharge)
		}
		fmt.Fprintf(out, "laws are proved in spec/lean; the compiler records these assumptions, it does not prove them; :lean <file.lean> states them\n")
	case "strict":
		session.Strict = !session.Strict
		if session.Strict {
			fmt.Fprintf(out, "strict profile on: recorded assumptions reject\n")
		} else {
			fmt.Fprintf(out, "strict profile off\n")
		}
	case "reset":
		session.Reset()
		fmt.Fprintf(out, "Environment reset.\n")
	case "typeof":
		if len(directive.Args) == 0 {
			c.fail("Usage: :typeof(expression)")
			return false
		}
		c.typeOf(strings.TrimSuffix(strings.TrimPrefix(input, ":typeof("), ")"))
	case "ptrsize":
		c.size(directive, "ptrsize", "ptr/uptr", &session.PtrSize)
	case "intsize":
		c.size(directive, "intsize", "int/uint", &session.IntSize)
	}
	return false
}

// size prints or sets the width of the session's machine-sized types
// (`:ptrsize`, `:intsize`).
func (c *console) size(directive *ast.REPLCommand, name, types string, bits *int) {
	switch len(directive.Args) {
	case 0:
		fmt.Fprintf(c.out, "%s size: %d bits\n", types, *bits)
	case 1:
		literal, isLiteral := directive.Args[0].(*ast.IntegerLiteral)
		switch {
		case !isLiteral:
			c.fail(fmt.Sprintf("Error: %s argument must be an integer literal", name))
		case literal.Value != 32 && literal.Value != 64:
			c.fail(fmt.Sprintf("Error: %s must be 32 or 64, got %d", name, literal.Value))
		default:
			*bits = int(literal.Value)
			fmt.Fprintf(c.out, "%s size set to %d bits\n", types, *bits)
		}
	default:
		c.fail(fmt.Sprintf("Usage: :%[1]s() or :%[1]s(32) or :%[1]s(64)", name))
	}
}

// syntaxErrors is what a session says about an input that does not parse.
func syntaxErrors(errs []*diagnostic.Diagnostic) error {
	return &compiler.DiagnosticError{Phase: "syntax", Diagnostics: errs}
}
