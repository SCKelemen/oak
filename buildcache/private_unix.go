//go:build unix

package buildcache

import (
	"errors"
	"fmt"
	"io/fs"
	"os"
	"syscall"
)

// isNotDir reports whether err indicates a path component is not a directory.
func isNotDir(err error) bool {
	return errors.Is(err, syscall.ENOTDIR)
}

// checkPrivate reads the owner and the permission bits. Access control
// lists are not consulted.
func checkPrivate(path string, info fs.FileInfo) error {
	stat, ok := info.Sys().(*syscall.Stat_t)
	if !ok {
		return &UntrustedError{path, "has no recorded owner"}
	}
	if user := os.Geteuid(); uint64(stat.Uid) != uint64(user) {
		return &UntrustedError{path, fmt.Sprintf("is owned by user %d, not by the current user (%d)", stat.Uid, user)}
	}
	if mode := info.Mode().Perm(); mode&0o022 != 0 {
		return &UntrustedError{path, fmt.Sprintf("is writable by its group or by others (mode %04o)", mode)}
	}
	return nil
}
