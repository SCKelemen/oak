// The wrappers select io.CopyBuffer's userspace path on file descriptors.
package main

import (
	"io"
	"os"
)

func main() {
	var scratch [32768]byte
	in := struct{ io.Reader }{os.Stdin}
	out := struct{ io.Writer }{os.Stdout}
	if _, err := io.CopyBuffer(out, in, scratch[:]); err != nil {
		os.Exit(1)
	}
}
