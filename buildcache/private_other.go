//go:build !unix

package buildcache

import "io/fs"

// checkPrivate has nothing to read on a platform without POSIX owners and
// permission bits (Windows, js, wasip1): the directory's own access control
// is what protects the proof caches there.
func checkPrivate(string, fs.FileInfo) error { return nil }

// isNotDir fails closed on platforms without syscall.ENOTDIR.
func isNotDir(error) bool { return false }
