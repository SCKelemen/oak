// The sweep driver checks one generated source against full-width oracle rows.
// sweep.py invokes this program with the carrier width and a batch directory.
package main

import (
	"bufio"
	"context"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"time"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/target"
)

type report struct {
	Check, Interp, C, Native string
	Cases                    int
	Rows                     []string // Native admission and evidence reported by the compiler.
}

func interpret(model *compiler.SemanticModel, dir string, width int) (int, error) {
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if failed, ok := evaluator.Eval(model.Tree.Root, env).(*object.Error); ok {
		return 0, fmt.Errorf("loading batch: %s", failed.Message)
	}
	f, err := os.Open(filepath.Join(dir, "cases.tsv"))
	if err != nil {
		return 0, err
	}
	defer f.Close()
	lines := bufio.NewScanner(f)
	count := 0
	for lines.Scan() {
		row := strings.Fields(lines.Text())
		if len(row) != 5 {
			return count, fmt.Errorf("malformed input row %d", count+1)
		}
		for _, word := range row[1:] {
			if _, err := strconv.ParseUint(word, 10, width); err != nil {
				return count, fmt.Errorf("row %d: %w", count+1, err)
			}
		}
		want, _ := strconv.ParseUint(row[4], 10, width)
		call := fmt.Sprintf("%s(u%d(%s),u%d(%s),u%d(%s))", row[0], width, row[1], width, row[2], width, row[3])
		p := parser.New(layout.New(scanner.New(call)))
		ast := p.ParseProgram()
		if len(p.Errors()) != 0 {
			return count, fmt.Errorf("parsing %s: %v", call, p.Errors())
		}
		result := evaluator.Eval(ast, env)
		got, ok := result.(*object.Integer)
		if !ok || uint64(got.Value) != want {
			return count, fmt.Errorf("%s expected unsigned bits %d, got %v", call, want, result)
		}
		count++
	}
	if err := lines.Err(); err != nil {
		return count, err
	}
	if count == 0 {
		return 0, fmt.Errorf("no input rows")
	}
	return count, nil
}

func linkAndRun(dir, file string, data []byte) error {
	path := filepath.Join(dir, file)
	if err := os.WriteFile(path, data, 0600); err != nil {
		return err
	}
	bin := filepath.Join(dir, "run-"+file)
	linkCtx, cancelLink := context.WithTimeout(context.Background(), 3*time.Minute)
	output, err := exec.CommandContext(linkCtx, "clang", "-std=c99", "-O1", path, filepath.Join(dir, "driver.c"), "-o", bin).CombinedOutput()
	linkTimeout := linkCtx.Err()
	cancelLink()
	if linkTimeout != nil {
		return fmt.Errorf("link %s: %w", file, linkTimeout)
	}
	if err != nil {
		return fmt.Errorf("link: %w: %.2000s", err, output)
	}
	runCtx, cancelRun := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancelRun()
	output, err = exec.CommandContext(runCtx, bin).CombinedOutput()
	if runCtx.Err() != nil {
		return fmt.Errorf("run %s: %w", file, runCtx.Err())
	}
	if err != nil {
		return fmt.Errorf("run: %w: %.2000s", err, output)
	}
	if strings.TrimSpace(string(output)) != "ok" {
		return fmt.Errorf("driver produced %q", output)
	}
	return nil
}

func status(err error) string {
	if err != nil {
		return err.Error()
	}
	return "ok"
}

func run(dir string, width int) (r report) {
	src, err := os.ReadFile(filepath.Join(dir, "batch.oak"))
	if err != nil {
		r.Check = err.Error()
		return
	}
	comp := compiler.New().WithSource("batch.oak", string(src)).WithTarget(target.Host())
	model, err := comp.Check().Get()
	r.Check = status(err)
	if err != nil {
		return
	}
	r.Cases, err = interpret(model, dir, width)
	r.Interp = status(err)
	cc, err := comp.EmitC().Get()
	if err == nil {
		err = linkAndRun(dir, "batch.c", []byte(cc))
	}
	r.C = status(err)
	comp = comp.WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			r.Rows = append(r.Rows, d.Message)
		}
	})
	obj, err := comp.EmitNativeObject(compiler.HostObjectFormat()).Get()
	if err == nil {
		err = linkAndRun(dir, "batch.o", obj)
	}
	r.Native = status(err)
	return
}

func main() {
	if runtime.GOARCH != "arm64" || len(os.Args) != 3 || (os.Args[1] != "32" && os.Args[1] != "64") {
		fmt.Fprintln(os.Stderr, "usage on arm64: check 32|64 batch-directory")
		os.Exit(2)
	}
	width, _ := strconv.Atoi(os.Args[1])
	if err := json.NewEncoder(os.Stdout).Encode(run(os.Args[2], width)); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
