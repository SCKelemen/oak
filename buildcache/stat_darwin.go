//go:build darwin || freebsd || netbsd || openbsd || dragonfly

package buildcache

import (
	"io/fs"
	"syscall"
)

type fileStatIdentity struct {
	Dev     uint64 `json:"dev"`
	Ino     uint64 `json:"ino"`
	Size    int64  `json:"size"`
	MtimeS  int64  `json:"mtime_s"`
	MtimeNS int64  `json:"mtime_ns"`
	CtimeS  int64  `json:"ctime_s"`
	CtimeNS int64  `json:"ctime_ns"`
}

func statIdentityOf(info fs.FileInfo) (fileStatIdentity, bool) {
	stat, ok := info.Sys().(*syscall.Stat_t)
	if !ok {
		return fileStatIdentity{}, false
	}
	return fileStatIdentity{
		Dev:     uint64(stat.Dev),
		Ino:     uint64(stat.Ino),
		Size:    int64(stat.Size),
		MtimeS:  int64(stat.Mtimespec.Sec),
		MtimeNS: int64(stat.Mtimespec.Nsec),
		CtimeS:  int64(stat.Ctimespec.Sec),
		CtimeNS: int64(stat.Ctimespec.Nsec),
	}, true
}
