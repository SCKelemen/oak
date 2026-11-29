// Package fmtcmd implements `oak fmt` (docs/spec/115-tooling.md): it
// canonicalizes whitespace in Oak source, and only when the rewrite
// preserves meaning.
package fmtcmd

import (
	"bytes"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/internal/fileutil"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// NewCommand returns `oak fmt`.
func NewCommand() *clix.Command {
	cmd := clix.NewCommand("fmt")
	cmd.Short = "canonicalize whitespace in Oak source (meaning-preserving)"
	cmd.Usage = "oak fmt [-l] [-w] [file.oak|dir|pattern]..."
	var list, write bool
	var paths []string
	cmd.Flags.BoolVar(clix.BoolVarOptions{
		FlagOptions: clix.FlagOptions{Name: "list", Short: "l", Usage: "list files whose formatting differs"},
		Value:       &list,
	})
	cmd.Flags.BoolVar(clix.BoolVarOptions{
		FlagOptions: clix.FlagOptions{Name: "write", Short: "w", Usage: "write the result back to the files"},
		Value:       &write,
	})
	cmd.Flags.ArgsVar(clix.ArgsVarOptions{Name: "paths", Usage: "files, directories, or patterns (default .)", Value: &paths})
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(format(ctx.App.Out, ctx.App.Err, paths, list, write))
	}
	return cmd
}

// format canonicalizes whitespace: CRLF to LF, trailing whitespace
// removed, runs of blank lines collapsed to one, exactly one final newline.
// A rewrite is refused unless both versions parse and preserve syntax and
// token contents, including metadata omitted by AST.String(). Without
// --list or --write, the formatted text is printed.
func format(stdout, stderr io.Writer, args []string, list, write bool) int {
	var paths []string
	for _, arg := range args {
		if pkgargs.IsPattern(arg) {
			root := strings.TrimSuffix(strings.TrimSuffix(arg, "..."), "/")
			if root == "" {
				root = "."
			}
			arg = root
		}
		paths = append(paths, arg)
	}
	if len(paths) == 0 {
		paths = []string{"."}
	}
	var files []string
	for _, path := range paths {
		info, err := os.Stat(path)
		if err != nil {
			fmt.Fprintf(stderr, "oak fmt: %v\n", err)
			return 1
		}
		if !info.IsDir() {
			files = append(files, path)
			continue
		}
		err = filepath.WalkDir(path, func(current string, entry os.DirEntry, walkErr error) error {
			if walkErr != nil {
				return walkErr
			}
			if entry.IsDir() {
				if current != path && (strings.HasPrefix(entry.Name(), ".") || entry.Name() == modules.VendorDir) {
					return filepath.SkipDir
				}
				return nil
			}
			if strings.HasSuffix(entry.Name(), ".oak") {
				files = append(files, current)
			}
			return nil
		})
		if err != nil {
			fmt.Fprintf(stderr, "oak fmt: %v\n", err)
			return 1
		}
	}
	status := 0
	for _, file := range files {
		original, err := os.ReadFile(file)
		if err != nil {
			fmt.Fprintf(stderr, "oak fmt: %v\n", err)
			status = 1
			continue
		}
		formatted := CanonicalWhitespace(original)
		changed := !bytes.Equal(formatted, original)
		// Always parse-validate: even when whitespace is already canonical,
		// a file with syntax errors must fail closed with a non-zero exit.
		if changed {
			if err := SameSyntax(file, original, formatted); err != nil {
				fmt.Fprintf(stderr, "oak fmt: %s left alone: %v\n", file, err)
				status = 1
				continue
			}
		} else if _, err := compiler.New().WithSource(file, string(original)).Parse().Get(); err != nil {
			fmt.Fprintf(stderr, "oak fmt: %s left alone: does not parse: %v\n", file, err)
			status = 1
			continue
		}
		if !write && !list {
			stdout.Write(formatted)
			continue
		}
		if !changed {
			continue
		}
		if list {
			fmt.Fprintln(stdout, file)
		}
		if write {
			if err := fileutil.Replace(file, string(formatted)); err != nil {
				fmt.Fprintf(stderr, "oak fmt: %v\n", err)
				status = 1
			}
		}
	}
	return status
}

// CanonicalWhitespace applies the formatting rules to a file's bytes.
func CanonicalWhitespace(text []byte) []byte {
	normalized := strings.ReplaceAll(string(text), "\r\n", "\n")
	lines := strings.Split(normalized, "\n")
	var out []string
	blank := 0
	for _, line := range lines {
		trimmed := strings.TrimRight(line, " \t")
		if trimmed == "" {
			blank++
			if blank > 1 {
				continue
			}
			out = append(out, "")
			continue
		}
		blank = 0
		out = append(out, trimmed)
	}
	for len(out) != 0 && out[len(out)-1] == "" {
		out = out[:len(out)-1]
	}
	if len(out) == 0 {
		return []byte{}
	}
	return []byte(strings.Join(out, "\n") + "\n")
}

// SameSyntax retains the parse/tree checks and also compares the normalized
// parser tokens: AST.String() omits some declaration and field metadata.
func SameSyntax(name string, original, formatted []byte) error {
	before, err := compiler.New().WithSource(name, string(original)).Parse().Get()
	if err != nil {
		return fmt.Errorf("does not parse: %v", err)
	}
	after, err := compiler.New().WithSource(name, string(formatted)).Parse().Get()
	if err != nil {
		return fmt.Errorf("formatted text does not parse: %v", err)
	}
	if before.Root.String() != after.Root.String() {
		return fmt.Errorf("formatting would change the syntax tree")
	}
	// Include layout's synthetic delimiters, but ignore source positions and
	// trivia/comments, whose whitespace the formatter intentionally changes.
	// STRING literals contain decoded bytes, including literal CR/LF and spaces.
	next := func(src token.Source) token.Token {
		for {
			tok := src.NextToken()
			if tok.TokenKind != token.TRIVIA && tok.TokenKind != token.COMMENT {
				return tok
			}
		}
	}
	beforeTokens := layout.New(scanner.New(string(original)))
	afterTokens := layout.New(scanner.New(string(formatted)))
	for {
		a, b := next(beforeTokens), next(afterTokens)
		if a.TokenKind != b.TokenKind || a.Literal != b.Literal {
			return fmt.Errorf("formatting would change the syntax tree")
		}
		if a.TokenKind == token.EOF {
			break
		}
	}
	return nil
}
