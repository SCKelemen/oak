package main

import (
	"fmt"
	"io/fs"
	"path/filepath"
)

func init() {
	var names []string
	var local, valid *workload
	setup := func(scale float64) {
		suffixes := [...]string{"/src/main.oak", "/目录/é", "/../other", "/../../outside", "//leaf", "/./leaf", "/bad\xff", "/leaf/"}
		names = make([]string, scaled(scale, 65536))
		size := 0
		for i := range names {
			names[i] = fmt.Sprintf("%04x%s", i&0xffff, suffixes[i%len(suffixes)])
			size += len(names[i])
		}
		local.items, valid.items = uint64(len(names)), uint64(len(names))
		local.bytes, valid.bytes = uint64(size), uint64(size)
	}
	local = register("path/is_local", "go", setup, func() uint64 {
		var sum uint64
		for _, name := range names {
			sum *= 31
			if filepath.IsLocal(name) {
				sum++
			}
		}
		return sum
	})
	valid = register("path/valid_fs_name", "go", setup, func() uint64 {
		var sum uint64
		for _, name := range names {
			sum *= 31
			if fs.ValidPath(name) {
				sum++
			}
		}
		return sum
	})
}
