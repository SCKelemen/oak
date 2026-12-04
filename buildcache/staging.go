package buildcache

import (
	"crypto/rand"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"

	"github.com/SCKelemen/oak/internal/childproc"
)

// A build never compiles into the path it was asked to write
// (docs/spec/115-tooling.md section 3.1). The C compiler writes a staging
// file in a private directory; what it left there is checked
// (CheckArtifact), stored (Store), and only then put at the output path
// (Deliver). The cache therefore holds what a compiler produced, not what a
// later reader found at a path the user named: `-o /dev/null` stores the
// executable and not the device's nothing, and two builds of one output
// never read a file that either is still writing.

// ErrEmpty and ErrNotRegular say why a file is not a compiled output.
var (
	ErrEmpty      = errors.New("empty file")
	ErrNotRegular = errors.New("not a regular file")
)

// CheckArtifact reports why the file at path is not a compiled output: it is
// missing (an error that is fs.ErrNotExist), not a regular file
// (ErrNotRegular; a symbolic link is not followed), or empty (ErrEmpty). A C
// compiler that exits 0 has produced nothing unless its output passes.
func CheckArtifact(path string) error {
	info, err := os.Lstat(path)
	if err != nil {
		return err
	}
	return checkInfo(info)
}

func checkInfo(info fs.FileInfo) error {
	switch {
	case !info.Mode().IsRegular():
		return ErrNotRegular
	case info.Size() == 0:
		return ErrEmpty
	}
	return nil
}

// openArtifact opens the file at path once CheckArtifact passes it, and
// checks again what was opened.
func openArtifact(path string) (*os.File, error) {
	invalid := func(err error) error {
		if errors.Is(err, ErrNotRegular) || errors.Is(err, ErrEmpty) {
			return &fs.PathError{Op: "read", Path: path, Err: err}
		}
		return err
	}
	if err := CheckArtifact(path); err != nil {
		return nil, invalid(err)
	}
	file, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	info, err := file.Stat()
	if err == nil {
		err = checkInfo(info)
	}
	if err != nil {
		file.Close()
		return nil, invalid(err)
	}
	return file, nil
}

// Deliver writes the regular, non-empty file at source — a staged build —
// to destination, the output path a build was asked for.
//
// Where destination is absent or a regular file it is replaced atomically:
// the copy is written under a new name beside it and renamed over it, so a
// reader, or another build of the same output, sees the old file or the new
// one and never a partial one. The new file is created with perm less the
// process's umask, as the C toolchain creates its own output (0o777 for an
// executable, 0o666 for an object), so a cached build has the mode of a
// compiled one.
//
// Where destination is something else that takes bytes — a device such as
// /dev/null, a FIFO — the file is written through it, since replacing it
// would destroy it. A directory is refused. A failed delivery leaves what
// was at destination.
func Deliver(source, destination string, perm os.FileMode) error {
	in, err := openArtifact(source)
	if err != nil {
		return err
	}
	defer in.Close()
	// Following a symbolic link, as the write would: one to a device is
	// written through, one to a regular file is itself replaced.
	if info, err := os.Stat(destination); err == nil && !info.Mode().IsRegular() {
		if info.IsDir() {
			return fmt.Errorf("%s is a directory", destination)
		}
		out, err := os.OpenFile(destination, os.O_WRONLY, 0)
		if err != nil {
			return err
		}
		return writeAll(out, in)
	}
	// Recorded as scratch where it is made, for the length of the copy: a
	// command that a signal ends meanwhile does not return from here, and
	// would leave the new name beside the output (internal/childproc).
	// Once renamed the name is gone, and the deferred removal finds
	// nothing.
	var out *os.File
	_, removeOut, err := childproc.MakeScratch(".oak-*.tmp", func() (string, error) {
		for try := 0; ; try++ {
			// O_EXCL: the name is this delivery's alone, and the kernel
			// applies the umask to perm.
			name := filepath.Join(filepath.Dir(destination), ".oak-"+rand.Text()+".tmp")
			created, err := os.OpenFile(name, os.O_WRONLY|os.O_CREATE|os.O_EXCL, perm)
			if err == nil {
				out = created
				return name, nil
			}
			if !errors.Is(err, fs.ErrExist) || try == 100 {
				return "", err
			}
		}
	})
	if err != nil {
		return fmt.Errorf("%s: %w", destination, cause(err))
	}
	defer removeOut()
	err = writeAll(out, in)
	if err == nil {
		err = os.Rename(out.Name(), destination)
	}
	if err != nil {
		os.Remove(out.Name())
		return fmt.Errorf("%s: %w", destination, cause(err))
	}
	return nil
}

// writeAll copies in to out and closes out.
func writeAll(out *os.File, in io.Reader) error {
	_, err := io.Copy(out, in)
	if closeErr := out.Close(); err == nil {
		err = closeErr
	}
	return err
}

// cause is the error under one that names a temporary path, for a message
// about the path the caller named.
func cause(err error) error {
	var pathErr *fs.PathError
	if errors.As(err, &pathErr) {
		return pathErr.Err
	}
	var linkErr *os.LinkError
	if errors.As(err, &linkErr) {
		return linkErr.Err
	}
	return err
}
