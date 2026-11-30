//go:build !darwin && !freebsd && !netbsd && !openbsd && !dragonfly && !linux

package buildcache

import "io/fs"

type fileStatIdentity struct {
	Dev     uint64 `json:"dev"`
	Ino     uint64 `json:"ino"`
	Size    int64  `json:"size"`
	MtimeS  int64  `json:"mtime_s"`
	MtimeNS int64  `json:"mtime_ns"`
	CtimeS  int64  `json:"ctime_s"`
	CtimeNS int64  `json:"ctime_ns"`
}

func statIdentityOf(fs.FileInfo) (fileStatIdentity, bool) {
	return fileStatIdentity{}, false
}
