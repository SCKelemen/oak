package server

import (
	"bytes"

	"github.com/SCKelemen/oak/internal/fmtcmd"
	"github.com/SCKelemen/oak/lsp"
)

// wireTextEdit is an LSP TextEdit.
type wireTextEdit struct {
	Range   wireRange `json:"range"`
	NewText string    `json:"newText"`
}

// formatDocument answers textDocument/formatting by running oak fmt's
// canonical whitespace rewrite and verifying fmtcmd.SameSyntax. It returns a
// single full-document TextEdit when formatting changes the text and preserves
// syntax, or an empty slice when the document is already canonical, does not
// parse, or would change syntax.
func (s *Server) formatDocument(path string) []wireTextEdit {
	text, ok := s.document(path)
	if !ok {
		return []wireTextEdit{}
	}
	original := []byte(text)
	formatted := fmtcmd.CanonicalWhitespace(original)
	if bytes.Equal(formatted, original) {
		return []wireTextEdit{}
	}
	if err := fmtcmd.SameSyntax(path, original, formatted); err != nil {
		return []wireTextEdit{}
	}
	end := documentEndPosition(text)
	return []wireTextEdit{{
		Range: wireRange{
			Start: wirePosition{Line: 0, Character: 0},
			End:   wirePos(end),
		},
		NewText: string(formatted),
	}}
}

// documentEndPosition returns the exact LSP UTF-16 end position of text.
// A document ending with a line terminator ends on the following line at
// character 0 so replacing [0:0, end) covers every character of the buffer.
func documentEndPosition(text string) lsp.Position {
	line := 0
	lineStart := 0
	for i := 0; i < len(text); i++ {
		if text[i] == '\r' {
			if i+1 < len(text) && text[i+1] == '\n' {
				i++
			}
			line++
			lineStart = i + 1
		} else if text[i] == '\n' {
			line++
			lineStart = i + 1
		}
	}
	lastLine := text[lineStart:]
	return lsp.Position{
		Line:      line,
		Character: lsp.UTF8ToUTF16Offset(lastLine, len(lastLine)),
	}
}
