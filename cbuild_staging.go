package main

// The staged build (docs/spec/115-tooling.md §3.1): the C compiler never
// writes the path a build was asked for. It writes into a private
// directory in the temporary directory; what it wrote is checked and then
// delivered. A build that fails leaves the old output in place, `-o
// /dev/null` caches the executable and not the device's nothing, and two
// builds of one output never share a file that either is still writing.

import (
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"

	"github.com/SCKelemen/oak/buildcache"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/childproc"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// compileC turns emitted C (and an optional asm companion object) into the
// executable at binary — or, for a freestanding target, the relocatable
// object — and reports whether it came from the build cache. compileStaged
// compiles, or copies the cached output, into a staging file; that file
// must be a regular, non-empty one, or the build failed whatever the C
// compiler's exit status said; it is then delivered to binary
// (buildcache.Deliver), with the .dSYM bundle a macOS debug build left
// beside it.
func compileC(stdout, stderr io.Writer, tgt target.Target, drv toolchain.Driver, code string, object []byte, inputs []compiler.LinkInput, binary string) (bool, error) {
	cached, _, err := compileCWithKey(stdout, stderr, stderr, tgt, drv, code, object, inputs, binary)
	return cached, err
}

// compileCWithKey is compileC returning the buildcache artifact key backing
// the delivered output when caching succeeded, and routing link-time notes
// (such as non-Darwin framework notices) to linkNotes.
func compileCWithKey(stdout, stderr, linkNotes io.Writer, tgt target.Target, drv toolchain.Driver, code string, object []byte, inputs []compiler.LinkInput, binary string) (bool, string, error) {
	// The staging directory is private (os.MkdirTemp, mode 0700) and in the
	// temporary directory, never beside the output: nothing appears in the
	// output's directory while the C compiler runs, and nobody who can write
	// that directory can replace what the cache is stored from.
	// Recorded as scratch where it is made: a signal that finds the build
	// in its own code, between the compile and the end of the delivery,
	// ends the process without returning from here (internal/childproc).
	stage, removeStage, err := childproc.MkdirScratch("", "oak-build-")
	if err != nil {
		return false, "", err
	}
	defer removeStage()
	staged := filepath.Join(stage, stagedName(binary))
	cached, exeKey, err := compileStaged(stdout, stderr, linkNotes, tgt, drv, code, object, inputs, staged)
	if err != nil {
		return false, "", err
	}
	if err := buildcache.CheckArtifact(staged); err != nil {
		wrote := "no file"
		switch {
		case errors.Is(err, buildcache.ErrEmpty):
			wrote = "an empty file"
		case !errors.Is(err, fs.ErrNotExist):
			wrote = "something other than a regular file"
		}
		return false, "", fmt.Errorf("the C compiler produced no output for %s (%s): it wrote %s", tgt, drv.Command(), wrote)
	}
	// The mode a C toolchain creates its output with, before the umask: an
	// executable's, or a plain file's for a relocatable object.
	perm := os.FileMode(0o777)
	if drv.Object {
		perm = 0o666
	}
	if err := buildcache.Deliver(staged, binary, perm); err != nil {
		return false, "", err
	}
	// The debug map goes beside an executable that is a file; an output
	// written through a device has no place for one.
	bundle := staged + ".dSYM"
	if info, err := os.Stat(bundle); err != nil || !info.IsDir() {
		return cached, exeKey, nil
	}
	if info, err := os.Lstat(binary); err != nil || !info.Mode().IsRegular() {
		return cached, exeKey, nil
	}
	if err := os.RemoveAll(binary + ".dSYM"); err != nil {
		return false, "", err
	}
	return cached, exeKey, os.CopyFS(binary+".dSYM", os.DirFS(bundle))
}

// deliverCachedArtifact delivers a verified cache artifact to destination with
// the C toolchain's output mode. When the cache artifact itself disappeared
// concurrently, it reports (false, nil) so the caller falls through to a full
// build; a destination failure is returned as an error.
func deliverCachedArtifact(cached, destination string, drvObject bool) (bool, error) {
	perm := os.FileMode(0o777)
	if drvObject {
		perm = 0o666
	}
	if err := buildcache.Deliver(cached, destination, perm); err != nil {
		if buildcache.CheckArtifact(cached) != nil {
			return false, nil
		}
		return false, err
	}
	return true, nil
}

// stagedName is the file name the C compiler writes in the staging
// directory: the output's own, which a Mach-O linker signs the executable
// under and dsymutil names the debug map after.
func stagedName(output string) string {
	name := filepath.Base(output)
	if name == "." || name == ".." || name == string(filepath.Separator) {
		return "program"
	}
	return name
}
