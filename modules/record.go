package modules

// Download records (docs/spec/115-tooling.md section 2): when the fetcher
// installs a module into the cache it writes a record beside the module's
// files — the archive digest that was verified and a hash of the extracted
// tree — so `oak mod verify` can later tell whether the cache entry still
// holds exactly what was downloaded.

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

// RecordFile is the name of the download record inside a cache entry.
const RecordFile = ".oakdigest"

// Record is a download record.
type Record struct {
	// Archive is the `sha256:<hex>` digest of the archive that was extracted.
	Archive string
	// Tree is the hash of the extracted files (TreeHash).
	Tree string
}

// TreeHash hashes every regular file under dir in sorted slash-separated
// relative path order using length-prefixed path and content framing so
// distinct file trees cannot collide. Symbolic links and non-regular files
// are refused so an attacker cannot smuggle an unhashed file into a cache
// entry that the module loader would later compile.
func TreeHash(dir string) (string, error) {
	root, err := filepath.Abs(dir)
	if err != nil {
		return "", err
	}
	if info, err := os.Lstat(root); err != nil {
		return "", err
	} else if info.Mode()&os.ModeSymlink != 0 {
		return "", fmt.Errorf("cached module root is a symbolic link")
	}
	var files []string
	err = filepath.WalkDir(root, func(path string, entry fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		rel, err := filepath.Rel(root, path)
		if err != nil {
			return err
		}
		if rel == "." {
			return nil
		}
		mode := entry.Type()
		if mode&os.ModeSymlink != 0 {
			return fmt.Errorf("cached module contains symbolic link %s", filepath.ToSlash(rel))
		}
		if entry.IsDir() {
			return nil
		}
		if !mode.IsRegular() {
			return fmt.Errorf("cached module contains non-regular entry %s", filepath.ToSlash(rel))
		}
		if rel == RecordFile {
			return nil
		}
		files = append(files, filepath.ToSlash(rel))
		return nil
	})
	if err != nil {
		return "", err
	}
	sort.Strings(files)
	hash := sha256.New()
	var lenBuf [8]byte
	writeFramed := func(b []byte) {
		binary.LittleEndian.PutUint64(lenBuf[:], uint64(len(b)))
		hash.Write(lenBuf[:])
		hash.Write(b)
	}
	for _, name := range files {
		data, err := os.ReadFile(filepath.Join(root, filepath.FromSlash(name)))
		if err != nil {
			return "", err
		}
		writeFramed([]byte(name))
		writeFramed(data)
	}
	return "sha256:" + hex.EncodeToString(hash.Sum(nil)), nil
}

// WriteRecord writes the download record for the module tree at dir.
func WriteRecord(dir, archiveDigest string) error {
	tree, err := TreeHash(dir)
	if err != nil {
		return err
	}
	text := fmt.Sprintf("archive %s\ntree %s\n", archiveDigest, tree)
	return os.WriteFile(filepath.Join(dir, RecordFile), []byte(text), 0o644)
}

// ReadRecord reads a cache entry's download record.
func ReadRecord(dir string) (Record, error) {
	text, err := os.ReadFile(filepath.Join(dir, RecordFile))
	if err != nil {
		return Record{}, err
	}
	var record Record
	for _, line := range strings.Split(string(text), "\n") {
		fields := strings.Fields(line)
		if len(fields) != 2 {
			continue
		}
		switch fields[0] {
		case "archive":
			record.Archive = fields[1]
		case "tree":
			record.Tree = fields[1]
		}
	}
	if record.Tree == "" {
		return Record{}, fmt.Errorf("%s: malformed download record", filepath.Join(dir, RecordFile))
	}
	return record, nil
}

// VerifyResult is one cached requirement's verification outcome.
type VerifyResult struct {
	Path    string
	Version string
	// State is "ok", "modified", "missing" (not in the cache), or
	// "unrecorded" (cached before records were written).
	State  string
	Detail string
}

// VerifyCachedEntry verifies one cached module directory against its download
// record and, when pinnedDigest is non-empty, against the manifest's pinned
// archive digest. It returns ("ok", "") only when the record exists, its
// archive digest matches any pin, no symlinks or non-regular entries exist,
// and the tree hash matches the recorded tree.
func VerifyCachedEntry(dir, pinnedDigest string) (state, detail string) {
	info, err := os.Lstat(dir)
	if err != nil {
		return "missing", ""
	}
	if info.Mode()&os.ModeSymlink != 0 {
		return "modified", "cached module root is a symbolic link"
	}
	if !info.IsDir() {
		return "missing", ""
	}
	record, err := ReadRecord(dir)
	if err != nil {
		return "unrecorded", "downloaded before records were kept; re-download to record it"
	}
	if pinnedDigest != "" && record.Archive != pinnedDigest {
		return "modified", fmt.Sprintf("archive %s, pinned %s", record.Archive, pinnedDigest)
	}
	tree, err := TreeHash(dir)
	if err != nil {
		return "modified", err.Error()
	}
	if tree != record.Tree {
		return "modified", fmt.Sprintf("tree %s, recorded %s", tree, record.Tree)
	}
	return "ok", ""
}

// VerifyCache checks every requirement of a manifest that the cache holds
// against its download record and any pinned archive digest.
func VerifyCache(cache string, manifest Manifest) []VerifyResult {
	var results []VerifyResult
	for _, requirement := range manifest.Requires {
		if _, replaced := manifest.Replaces[requirement.Path]; replaced {
			continue
		}
		result := VerifyResult{Path: requirement.Path, Version: requirement.Version.String()}
		dir := CacheDir(cache, requirement.Path, requirement.Version)
		result.State, result.Detail = VerifyCachedEntry(dir, requirement.Digest)
		results = append(results, result)
	}
	return results
}
