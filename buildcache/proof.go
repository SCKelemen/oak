package buildcache

import (
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"sync"
)

// The proof caches (docs/spec/115-tooling.md section 3.2) hold what a later
// run takes as found: the verifier's verdict for each natively lowered body
// (compiler/verdict_cache.go) and the solver executable `oak prove` builds
// from its Oak sources (oaksolver.go). A cached verdict stands in for a
// verification and a cached solver is executed, so both live in one
// directory that only the current user may write, and an entry is read only
// when its directory and its file pass CheckPrivateDir and CheckPrivateFile.
// The entries are not authenticated: whoever writes the directory as the
// current user decides what a build accepts.

// ProofVerdicts and ProofSolver name the proof caches: each is a directory
// of that name in the proof-cache directory.
const (
	ProofVerdicts = "verdict"
	ProofSolver   = "solver"
)

// proofDirs returns the directories oak creates for the proof caches, from
// the one the environment names down to the proof-cache directory, or
// ErrDisabled. $OAKPROOFCACHE names the proof-cache directory itself, so
// the proof caches can be kept while the build cache is off; unset, it is
// proof/ under the cache root (Dir), and off when the root is.
func proofDirs() ([]string, error) {
	if explicit := os.Getenv("OAKPROOFCACHE"); explicit != "" {
		if explicit == "off" {
			return nil, ErrDisabled
		}
		dir, err := filepath.Abs(explicit)
		if err != nil {
			return nil, err
		}
		return []string{dir}, nil
	}
	root, err := Dir()
	if err != nil {
		return nil, err
	}
	return []string{root, filepath.Join(root, "proof")}, nil
}

// ProofDir returns the proof-cache directory, or ErrDisabled. It does not
// touch the file system.
func ProofDir() (string, error) {
	dirs, err := proofDirs()
	if err != nil {
		return "", err
	}
	return dirs[len(dirs)-1], nil
}

// ProofCacheDir returns the directory of the named proof cache
// (ProofVerdicts, ProofSolver). Every directory from the one the environment
// names down to it is created with mode 0700 when missing and must pass
// CheckPrivateDir; nothing is created below a directory that fails. The
// error is ErrDisabled when the proof caches are off and an *UntrustedError
// when a directory is not private.
func ProofCacheDir(name string) (string, error) {
	dirs, err := proofDirs()
	if err != nil {
		return "", err
	}
	dirs = append(dirs, filepath.Join(dirs[len(dirs)-1], name))
	for i, dir := range dirs {
		if i == 0 {
			err = os.MkdirAll(dir, 0o700)
		} else if err = os.Mkdir(dir, 0o700); errors.Is(err, fs.ErrExist) {
			err = nil
		}
		if err != nil {
			return "", err
		}
		if err := CheckPrivateDir(dir); err != nil {
			return "", err
		}
	}
	return dirs[len(dirs)-1], nil
}

// CleanProof removes the proof caches and returns their directories. Like
// Clean it touches only the named subdirectories of the resolved
// proof-cache directory. Under the cache root that directory is oak's own
// proof/: a symbolic link in its place would send the removal somewhere
// else, and is refused.
func CleanProof() ([]string, error) {
	dirs, err := proofDirs()
	if err != nil {
		return nil, err
	}
	dir := dirs[len(dirs)-1]
	if len(dirs) > 1 {
		if info, err := os.Lstat(dir); err == nil && info.Mode()&fs.ModeSymlink != 0 {
			return nil, &UntrustedError{dir, "is a symbolic link, not a directory"}
		}
	}
	removed := []string{filepath.Join(dir, ProofVerdicts), filepath.Join(dir, ProofSolver)}
	for _, cache := range removed {
		if err := os.RemoveAll(cache); err != nil {
			return removed, err
		}
	}
	return removed, nil
}

// An UntrustedError reports cached state the current user may not have
// written: the directory or file at Path belongs to someone else, others
// may write it, or it is not the kind of file oak put there.
type UntrustedError struct {
	Path   string
	Reason string
}

func (e *UntrustedError) Error() string { return e.Path + " " + e.Reason }

// CheckPrivateDir reports whether cached state may be trusted in dir: dir
// must be a directory, not a symbolic link to one, owned by the current
// user, that neither its group nor others may write. A directory that
// exists and fails is an *UntrustedError. The directories above dir are not
// examined: where the cache root is placed is the user's choice.
func CheckPrivateDir(dir string) error {
	info, err := os.Lstat(dir)
	if err != nil {
		return err
	}
	if info.Mode()&fs.ModeSymlink != 0 {
		return &UntrustedError{dir, "is a symbolic link, not a directory"}
	}
	if !info.IsDir() {
		return &UntrustedError{dir, "is not a directory"}
	}
	return checkPrivate(dir, info)
}

// CheckPrivateFile is CheckPrivateDir's test for a regular file: the
// solver executable, before it is run.
func CheckPrivateFile(path string) error {
	info, err := os.Lstat(path)
	if err != nil {
		return err
	}
	if !info.Mode().IsRegular() {
		return &UntrustedError{path, "is not a regular file"}
	}
	return checkPrivate(path, info)
}

// ReadPrivateFile returns the contents of a file that passes
// CheckPrivateFile. Nothing but a regular file is opened, and the owner and
// mode are read from the open file, so the bytes returned are those of the
// file that was checked.
func ReadPrivateFile(path string) ([]byte, error) {
	named, err := os.Lstat(path)
	if err != nil {
		return nil, err
	}
	if !named.Mode().IsRegular() {
		return nil, &UntrustedError{path, "is not a regular file"}
	}
	file, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer file.Close()
	info, err := file.Stat()
	if err != nil {
		return nil, err
	}
	if !info.Mode().IsRegular() || !os.SameFile(named, info) {
		return nil, &UntrustedError{path, "is not a regular file"}
	}
	if err := checkPrivate(path, info); err != nil {
		return nil, err
	}
	return io.ReadAll(file)
}

// noticed holds what Notice has reported.
var noticed sync.Map

// Notice says on standard error that cached state was not used, why, and
// what is done instead. It speaks once per process for each cache and
// scope (the directory concerned), so a build that consults the same
// refused cache for every body reports it once.
func Notice(cache, scope string, err error, instead string) {
	if _, repeated := noticed.LoadOrStore(cache+"\x00"+scope, true); repeated {
		return
	}
	fmt.Fprintf(os.Stderr, "oak: %s not used: %v; %s\n", cache, err, instead)
}
