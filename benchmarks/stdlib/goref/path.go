package main

import (
	"fmt"
	"io/fs"
	"path"
	"path/filepath"
	"strings"
)

func init() {
	var names, longNames []string
	var local, valid, short, long *workload
	setup := func(scale float64) {
		suffixes := [...]string{"/src/main.oak", "/目录/é", "/../other", "/../../outside", "//leaf", "/./leaf", "/bad\xff", "/leaf/"}
		names = make([]string, scaled(scale, 65536))
		size := 0
		for i := range names {
			names[i] = fmt.Sprintf("%04x%s", i&0xffff, suffixes[i%len(suffixes)])
			size += len(names[i])
		}
		for _, job := range []*workload{local, valid, short} {
			job.items, job.bytes = uint64(len(names)), uint64(size)
		}
		const width = 1025
		longNames = make([]string, scaled(scale, 4096))
		for i := range longNames {
			row := []byte(strings.Repeat("a", width))
			switch i % 4 {
			case 0:
				row[0] = '/'
			case 1:
				row[width/2] = '/'
			case 2:
				row[width-1] = '/'
			}
			longNames[i] = string(row)
		}
		long.items, long.bytes = uint64(len(longNames)), uint64(len(longNames)*width)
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
	split := func(rows []string) uint64 {
		var sum uint64
		for _, name := range rows {
			dir, _ := path.Split(name)
			sum = sum*31 + uint64(len(dir))
		}
		return sum
	}
	short = register("path/split_short", "go", setup, func() uint64 { return split(names) })
	long = register("path/split_long", "go", setup, func() uint64 { return split(longNames) })
}
