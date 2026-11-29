// Package cleancmd implements `oak clean` (docs/spec/115-tooling.md): it
// removes the build cache with the proof caches, or the module cache, and
// only an explicit cache location — the tool never guesses a directory to
// delete.
package cleancmd

import (
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/buildcache"
	"github.com/SCKelemen/oak/internal/cliapp"
)

// NewCommand returns `oak clean`.
func NewCommand() *clix.Command {
	cmd := clix.NewCommand("clean")
	cmd.Short = "remove the build and proof caches or the module cache"
	cmd.Usage = "oak clean [--cache] [--modcache]"
	var buildCache, modcache bool
	cmd.Flags.BoolVar(clix.BoolVarOptions{
		FlagOptions: clix.FlagOptions{Name: "cache", Usage: "remove the build cache ($OAKCACHE) and the proof caches: native verdicts and the oak prove solver (under $OAKCACHE, or $OAKPROOFCACHE)", CommandLineOnly: true},
		Value:       &buildCache,
	})
	cmd.Flags.BoolVar(clix.BoolVarOptions{
		FlagOptions: clix.FlagOptions{Name: "modcache", Usage: "empty the module cache named by $OAKMODCACHE", CommandLineOnly: true},
		Value:       &modcache,
	})
	cmd.Flags.MarkOneRequired("cache", "modcache")
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(clean(ctx.App.Out, ctx.App.Err, buildCache, modcache))
	}
	return cmd
}

// clean removes the build cache and the proof caches and empties
// $OAKMODCACHE, as asked; only a $OAKMODCACHE that is a directory is
// emptied.
func clean(stdout, stderr io.Writer, buildCache, modcache bool) int {
	if buildCache {
		// --cache covers every cache under the cache root
		// (docs/spec/115-tooling.md §3.1, §3.2). OAKCACHE=off leaves the
		// proof caches to remove when OAKPROOFCACHE names their directory.
		build, buildErr := buildcache.Clean()
		proof, proofErr := buildcache.CleanProof()
		buildOff := errors.Is(buildErr, buildcache.ErrDisabled)
		proofOff := errors.Is(proofErr, buildcache.ErrDisabled)
		if buildOff && proofOff {
			fmt.Fprintf(stderr, "oak clean: %v\n", buildErr)
			return 1
		}
		if !buildOff {
			if buildErr != nil {
				fmt.Fprintf(stderr, "oak clean: %v\n", buildErr)
				return 1
			}
			fmt.Fprintf(stdout, "removed build cache %s\n", build)
		}
		if !proofOff {
			if proofErr != nil {
				fmt.Fprintf(stderr, "oak clean: %v\n", proofErr)
				return 1
			}
			for _, dir := range proof {
				fmt.Fprintf(stdout, "removed proof cache %s\n", dir)
			}
		}
	}
	if !modcache {
		return 0
	}
	cache := os.Getenv("OAKMODCACHE")
	if cache == "" {
		fmt.Fprintln(stderr, "oak clean: OAKMODCACHE is not set; nothing to remove")
		return 1
	}
	info, err := os.Stat(cache)
	if err != nil || !info.IsDir() {
		fmt.Fprintf(stderr, "oak clean: %s is not a directory\n", cache)
		return 1
	}
	entries, err := os.ReadDir(cache)
	if err != nil {
		fmt.Fprintf(stderr, "oak clean: %v\n", err)
		return 1
	}
	for _, entry := range entries {
		if err := os.RemoveAll(filepath.Join(cache, entry.Name())); err != nil {
			fmt.Fprintf(stderr, "oak clean: %v\n", err)
			return 1
		}
	}
	noun := "entries"
	if len(entries) == 1 {
		noun = "entry"
	}
	fmt.Fprintf(stdout, "removed %d %s from %s\n", len(entries), noun, cache)
	return 0
}
