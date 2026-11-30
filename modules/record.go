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
	entries := make(map[string][]byte, len(files))
	for _, name := range files {
		data, err := os.ReadFile(filepath.Join(root, filepath.FromSlash(name)))
		if err != nil {
			return "", err
		}
		entries[name] = data
	}
	return treeHashEntries(entries), nil
}

// treeHashEntries hashes a map of slash-separated relative paths to file bytes
// using length-prefixed path and content framing in sorted path order.
func treeHashEntries(entries map[string][]byte) string {
	files := make([]string, 0, len(entries))
	for name := range entries {
		files = append(files, name)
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
		writeFramed([]byte(name))
		writeFramed(entries[name])
	}
	return "sha256:" + hex.EncodeToString(hash.Sum(nil))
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
// archive digest and the verified archive stored in the module cache.
func VerifyCachedEntry(dir, pinnedDigest string) (state, detail string) {
	return VerifyCachedEntryInCache("", dir, pinnedDigest)
}

// VerifyCachedEntryInCache verifies one cached module directory inside cache
// against its download record and, when pinnedDigest is non-empty, against the
// verified archive bound to pinnedDigest. Rewriting the co-located .oakdigest
// file after editing cached module files cannot pass verification because the
// archive's SHA-256 must match pinnedDigest and its extracted tree hash must
// match TreeHash(dir).
func VerifyCachedEntryInCache(cache, dir, pinnedDigest string) (state, detail string) {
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
	if pinnedDigest != "" {
		if err := verifyTreeAgainstPinnedArchive(cache, dir, pinnedDigest, tree); err != nil {
			return "modified", err.Error()
		}
	}
	return "ok", ""
}

// verifyTreeAgainstPinnedArchive locates the cached archive for pinnedDigest,
// verifies its SHA-256 equals pinnedDigest, computes its extracted tree hash in
// memory, and confirms it equals tree.
func verifyTreeAgainstPinnedArchive(cache, dir, pinnedDigest, tree string) error {
	wantHex, err := ParseDigest(pinnedDigest)
	if err != nil {
		return err
	}
	archivePath, err := locatePinnedArchive(cache, dir, pinnedDigest)
	if err != nil {
		return err
	}
	info, err := os.Lstat(archivePath)
	if err != nil {
		return fmt.Errorf("verified archive for %s is missing; re-run oak mod download", pinnedDigest)
	}
	if info.Mode()&os.ModeSymlink != 0 {
		return fmt.Errorf("cached archive %s is a symbolic link", archivePath)
	}
	if !info.Mode().IsRegular() {
		return fmt.Errorf("cached archive %s is not a regular file", archivePath)
	}
	if info.Size() > MaxArchiveBytes {
		return fmt.Errorf("cached archive exceeds %d bytes", MaxArchiveBytes)
	}
	f, err := os.Open(archivePath)
	if err != nil {
		return err
	}
	defer f.Close()
	archiveBytes, err := readBounded(f, MaxArchiveBytes)
	if err != nil {
		return err
	}
	sum := sha256.Sum256(archiveBytes)
	if actual := hex.EncodeToString(sum[:]); actual != wantHex {
		return fmt.Errorf("cached archive digest sha256:%s does not match pinned %s", actual, pinnedDigest)
	}
	archiveTree, err := ArchiveTreeHash(archiveBytes)
	if err != nil {
		return fmt.Errorf("cached archive %s: %v", pinnedDigest, err)
	}
	if tree != archiveTree {
		return fmt.Errorf("tree %s does not match pinned archive tree %s", tree, archiveTree)
	}
	return nil
}

func locatePinnedArchive(cache, dir, pinnedDigest string) (string, error) {
	if cache != "" {
		return ArchiveCachePath(cache, pinnedDigest)
	}
	abs, err := filepath.Abs(dir)
	if err != nil {
		return "", err
	}
	cur := filepath.Dir(abs)
	for {
		candidate, err := ArchiveCachePath(cur, pinnedDigest)
		if err != nil {
			return "", err
		}
		if _, statErr := os.Lstat(candidate); statErr == nil {
			return candidate, nil
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			break
		}
		cur = parent
	}
	return "", fmt.Errorf("verified archive for %s is missing; re-run oak mod download", pinnedDigest)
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
		result.State, result.Detail = VerifyCachedEntryInCache(cache, dir, requirement.Digest)
		results = append(results, result)
	}
	return results
}
