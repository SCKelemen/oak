package main

// What a command of this package read, entered for the one rule every
// command asks before it writes (internal/outpath;
// docs/spec/115-tooling.md section 1b): a command does not write over
// what it read.

import (
	"path/filepath"
	"strings"

	"github.com/SCKelemen/oak/buildcache"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/outpath"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/target"
)

// readInto returns the observer that enters in read each file a
// compilation reads from the disk (compiler.Compilation.WithInputObserver):
// the build knows what it read once it has emitted anything, without
// loading its program a second time.
func readInto(read *outpath.Inputs) func(compiler.InputKind, string) {
	return func(kind compiler.InputKind, path string) {
		switch kind {
		case compiler.InputManifest:
			read.Add(outpath.Manifest, path)
		case compiler.InputLinked:
			read.Add(outpath.Linked, path)
		default:
			read.Add(outpath.Source, path)
		}
	}
}

// readOfBuild is what one emission recorded as read (compiler.BuildInputs):
// its sources and manifests, and the objects its manifests link.
func readOfBuild(inputs compiler.BuildInputs) *outpath.Inputs {
	read := &outpath.Inputs{}
	for _, file := range inputs.Files {
		read.Add(kindOfFile(file), file)
	}
	for _, link := range inputs.Links {
		if link.Kind == "object" {
			read.Add(outpath.Linked, link.Path)
		}
	}
	return read
}

// readOfTree is what the loader read for a checked program: the files of
// its packages and their manifests, or the one file of a program that is
// one text.
func readOfTree(tree *compiler.SyntaxTree) *outpath.Inputs {
	read := &outpath.Inputs{}
	if tree == nil {
		return read
	}
	if tree.Modules == nil {
		read.Add(outpath.Source, tree.Source.Path)
		return read
	}
	for _, file := range tree.Modules.SourceFiles {
		read.Add(kindOfFile(file), file)
	}
	for _, link := range tree.Modules.Links {
		if link.Kind == "object" {
			read.Add(outpath.Linked, link.Path)
		}
	}
	return read
}

// readOfManifest is what a build that the front-end cache recorded read
// (buildcache.FrontendManifest): its sources and manifests, and the
// objects its manifests link, which the record does not tell apart. input
// is the package or the file the build was given; a file given alone is a
// source whatever it is named.
func readOfManifest(manifest *buildcache.FrontendManifest, input string) *outpath.Inputs {
	read := &outpath.Inputs{}
	given, _ := filepath.Abs(input)
	for _, file := range manifest.Inputs {
		switch {
		case filepath.Base(file.Path) == modules.ManifestFile:
			read.Add(outpath.Manifest, file.Path)
		case file.Path == given || strings.HasSuffix(file.Path, ".oak") || strings.HasSuffix(file.Path, ".oakasm"):
			read.Add(outpath.Source, file.Path)
		default:
			read.Add(outpath.Linked, file.Path)
		}
	}
	return read
}

// kindOfFile tells a manifest from a source among the files a loader
// records (compiler.ModuleInfo.SourceFiles), which holds no other kind.
func kindOfFile(path string) outpath.Kind {
	if filepath.Base(path) == modules.ManifestFile {
		return outpath.Manifest
	}
	return outpath.Source
}

// namedOutput names the path of a build's program as the command line
// gave it: the value of -o, or the default name.
func namedOutput(o buildOptions, output string) outpath.Output {
	if o.output != "" {
		return outpath.Flag("-o", output)
	}
	return outpath.Default(output)
}

// oakLinkedName is the path at which an executable that the Oak assembler
// links is written (docs/spec/94-assembler.md section 9): the output less
// a `.o`, and with `.elf` for a freestanding image.
func oakLinkedName(output, link string) string {
	output = strings.TrimSuffix(output, ".o")
	if link == "oak-image" && !strings.HasSuffix(output, ".elf") {
		output += ".elf"
	}
	return output
}

// programOutputs names the paths at which a build writes its program: the
// output as it is written, which is not always as it was given, and the
// debug map that a --debug build on macOS replaces beside it
// (compileCWithKey removes the old bundle before it copies the new one).
func programOutputs(o buildOptions, tgt target.Target, output string, emitC bool) []outpath.Output {
	given := namedOutput(o, output)
	if emitC {
		return []outpath.Output{given}
	}
	if (o.link == "oak" && !tgt.Freestanding()) || o.link == "oak-image" {
		if written := oakLinkedName(output, o.link); written != output {
			return []outpath.Output{outpath.Derived("the executable", written, given.String())}
		}
		return []outpath.Output{given}
	}
	outputs := []outpath.Output{given}
	if o.debug && tgt.OS == target.OSDarwin {
		outputs = append(outputs, outpath.Derived("the debug map", output+".dSYM", given.String()))
	}
	return outputs
}
