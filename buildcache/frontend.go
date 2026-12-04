package buildcache

import (
	"encoding/json"
	"errors"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"sort"
	"strings"
	"sync"
	"time"

	"github.com/SCKelemen/oak/internal/childproc"
)

// FrontendManifestVersion identifies the schema of front-end cache manifests.
// Any entry with another version is treated as a miss.
const FrontendManifestVersion = 1

// FrontendInput records one file read during compilation and its SHA-256
// content digest. RealPath, when non-empty, binds symlinks to their resolved
// target so repointing a symlink invalidates the entry even when bytes match.
type FrontendInput struct {
	Path     string `json:"path"`
	RealPath string `json:"real_path,omitempty"`
	SHA256   string `json:"sha256"`
}

// FrontendDir records a package directory scanned for source files during
// compilation. Adding, deleting, or renaming a matching file, or repointing a
// symlinked directory, invalidates the manifest.
type FrontendDir struct {
	Path         string   `json:"path"`
	RealPath     string   `json:"real_path,omitempty"`
	IncludeAsm   bool     `json:"include_asm,omitempty"`
	IncludeTests bool     `json:"include_tests,omitempty"`
	Files        []string `json:"files"`
}

// FrontendEnv records one environment variable observed during compilation.
// Set distinguishes an empty variable ("") from an unset one.
type FrontendEnv struct {
	Name  string `json:"name"`
	Set   bool   `json:"set"`
	Value string `json:"value,omitempty"`
}

// FrontendCachedModule records a dependency directory loaded from $OAKMODCACHE
// whose download record and tree hash must still verify.
type FrontendCachedModule struct {
	Dir          string `json:"dir"`
	PinnedDigest string `json:"pinned_digest,omitempty"`
	TreeHash     string `json:"tree_hash"`
	RecordDigest string `json:"record_digest,omitempty"`
}

// FrontendManifest records the complete input set and artifact reference of a
// successful front-end + C build so an unchanged rebuild can skip parsing,
// module elaboration, checking, lowering, code generation, and C compilation.
//
// Manifests live under $OAKCACHE/build/frontend/<shard>/<key>.json in private
// (0700) directories checked by CheckPrivateDir and ReadPrivateFile so another
// user cannot plant a manifest. Clean removes all of $OAKCACHE/build/.
type FrontendManifest struct {
	Version       int                    `json:"version"`
	Key           string                 `json:"key"`
	ExeKey        string                 `json:"exe_key"`
	DefaultOutput string                 `json:"default_output,omitempty"`
	InputSpelling string                 `json:"input_spelling,omitempty"`
	Stderr        string                 `json:"stderr,omitempty"`
	Inputs        []FrontendInput        `json:"inputs"`
	Dirs          []FrontendDir          `json:"dirs,omitempty"`
	AbsentFiles   []string               `json:"absent_files,omitempty"`
	NoSourceDirs  []string               `json:"no_source_dirs,omitempty"`
	CachedModules []FrontendCachedModule `json:"cached_modules,omitempty"`
	Env           []FrontendEnv          `json:"env,omitempty"`
	MeasuredEnv   []FrontendEnv          `json:"measured_env,omitempty"`
}

func frontendRoot() (string, error) {
	dir, err := Dir()
	if err != nil {
		return "", err
	}
	return filepath.Join(dir, "build", "frontend"), nil
}

func frontendShardDir(key string) (root, shard string, err error) {
	if !validDigest(key) {
		return "", "", errors.New("malformed cache key")
	}
	root, err = frontendRoot()
	if err != nil {
		return "", "", err
	}
	return root, filepath.Join(root, key[:2]), nil
}

// LookupFrontend reads and structurally validates the owner-checked front-end
// manifest for key. Any missing, corrupt, or untrusted entry is a miss.
func LookupFrontend(key string) (*FrontendManifest, bool) {
	root, shard, err := frontendShardDir(key)
	if err != nil {
		return nil, false
	}
	if err := CheckPrivateDir(root); err != nil {
		return nil, false
	}
	if err := CheckPrivateDir(shard); err != nil {
		return nil, false
	}
	data, err := ReadPrivateFile(filepath.Join(shard, key+".json"))
	if err != nil {
		return nil, false
	}
	var m FrontendManifest
	if json.Unmarshal(data, &m) != nil {
		return nil, false
	}
	if m.Version != FrontendManifestVersion || m.Key != key || !validDigest(m.ExeKey) || len(m.Inputs) == 0 {
		return nil, false
	}
	return &m, true
}

// StoreFrontend atomically publishes a front-end manifest inside private
// (0700) directories under $OAKCACHE/build/frontend/.
func StoreFrontend(m FrontendManifest) error {
	if m.Version == 0 {
		m.Version = FrontendManifestVersion
	}
	if m.Version != FrontendManifestVersion || !validDigest(m.Key) || !validDigest(m.ExeKey) || len(m.Inputs) == 0 {
		return errors.New("invalid front-end cache manifest")
	}
	dir, err := Dir()
	if err != nil {
		return err
	}
	buildDir := filepath.Join(dir, "build")
	if err := os.MkdirAll(buildDir, 0o755); err != nil {
		return err
	}
	root := filepath.Join(buildDir, "frontend")
	if err := os.Mkdir(root, 0o700); err != nil && !errors.Is(err, fs.ErrExist) {
		return err
	}
	if err := CheckPrivateDir(root); err != nil {
		return err
	}
	shard := filepath.Join(root, m.Key[:2])
	if err := os.Mkdir(shard, 0o700); err != nil && !errors.Is(err, fs.ErrExist) {
		return err
	}
	if err := CheckPrivateDir(shard); err != nil {
		return err
	}
	data, err := json.Marshal(m)
	if err != nil {
		return err
	}
	work, removeWork, err := childproc.MkdirScratch(shard, ".frontend-")
	if err != nil {
		return err
	}
	defer removeWork()
	staged := filepath.Join(work, "manifest.json")
	if err := os.WriteFile(staged, data, 0o600); err != nil {
		return err
	}
	if err := os.Rename(staged, filepath.Join(shard, m.Key+".json")); err != nil {
		return err
	}
	// Best-effort: record the running executable's stat-verified SHA-256 inside
	// the private frontend directory so subsequent processes avoid re-hashing
	// the entire compiler binary when its inode and kernel ctime are unchanged.
	storeSelfDigestMemo(root)
	return nil
}

type selfDigestMemo struct {
	Path   string           `json:"path"`
	Stat   fileStatIdentity `json:"stat"`
	SHA256 string           `json:"sha256"`
}

var (
	selfDigestMu     sync.Mutex
	selfDigestCached string
)

func selfExecutableStat() (path string, stat fileStatIdentity, ok bool) {
	candidate := ""
	if runtime.GOOS == "linux" {
		if info, err := os.Stat("/proc/self/exe"); err == nil && info.Mode().IsRegular() {
			if st, ok := statIdentityOf(info); ok {
				if real, err := filepath.EvalSymlinks("/proc/self/exe"); err == nil {
					return real, st, true
				}
			}
		}
	}
	exe, err := os.Executable()
	if err != nil {
		return "", fileStatIdentity{}, false
	}
	candidate, err = filepath.EvalSymlinks(exe)
	if err != nil {
		return "", fileStatIdentity{}, false
	}
	info, err := os.Stat(candidate)
	if err != nil || !info.Mode().IsRegular() {
		return "", fileStatIdentity{}, false
	}
	st, ok := statIdentityOf(info)
	if !ok {
		return "", fileStatIdentity{}, false
	}
	return candidate, st, true
}

func statTrustableForMemo(st fileStatIdentity) bool {
	// Require either sub-second ctime precision (APFS/ext4/xfs/tmpfs) or a
	// ctime at least 2 seconds in the past to avoid coarse-tick races.
	if st.CtimeNS != 0 {
		return true
	}
	return time.Since(time.Unix(st.CtimeS, st.CtimeNS)) >= 2*time.Second
}

// CachedExecutableDigest returns the SHA-256 of the running compiler
// executable, matching ExecutableDigest. When an owner-checked sidecar under
// $OAKCACHE/build/frontend/self.memo matches the running binary's resolved
// path, device, inode, size, mtime, and unforgeable kernel ctime, it avoids
// re-reading and re-hashing the compiler binary on warm cache hits.
func CachedExecutableDigest() (string, error) {
	selfDigestMu.Lock()
	cached := selfDigestCached
	selfDigestMu.Unlock()
	if cached != "" {
		return cached, nil
	}
	if root, err := frontendRoot(); err == nil && CheckPrivateDir(root) == nil {
		if path, st, ok := selfExecutableStat(); ok && statTrustableForMemo(st) {
			if data, err := ReadPrivateFile(filepath.Join(root, "self.memo")); err == nil {
				var memo selfDigestMemo
				if json.Unmarshal(data, &memo) == nil && memo.Path == path && memo.Stat == st && validDigest(memo.SHA256) {
					selfDigestMu.Lock()
					selfDigestCached = memo.SHA256
					selfDigestMu.Unlock()
					return memo.SHA256, nil
				}
			}
		}
	}
	digest, err := ExecutableDigest()
	if err != nil {
		return "", err
	}
	selfDigestMu.Lock()
	selfDigestCached = digest
	selfDigestMu.Unlock()
	return digest, nil
}

func storeSelfDigestMemo(root string) {
	if CheckPrivateDir(root) != nil {
		return
	}
	path, st, ok := selfExecutableStat()
	if !ok {
		return
	}
	digest, err := CachedExecutableDigest()
	if err != nil || !validDigest(digest) {
		return
	}
	data, err := json.Marshal(selfDigestMemo{Path: path, Stat: st, SHA256: digest})
	if err != nil {
		return
	}
	work, removeWork, err := childproc.MkdirScratch(root, ".self-")
	if err != nil {
		return
	}
	defer removeWork()
	staged := filepath.Join(work, "self.memo")
	if err := os.WriteFile(staged, data, 0o600); err != nil {
		return
	}
	_ = os.Rename(staged, filepath.Join(root, "self.memo"))
}

// RemoveFrontend deletes a front-end manifest when its directory is private.
func RemoveFrontend(key string) {
	root, shard, err := frontendShardDir(key)
	if err != nil {
		return
	}
	if CheckPrivateDir(root) != nil || CheckPrivateDir(shard) != nil {
		return
	}
	_ = os.Remove(filepath.Join(shard, key+".json"))
}

// ListSourceDir returns the sorted source filenames in dir that the compiler's
// package loader would read: non-directory, non-hidden `*.oak` files
// (excluding `*_test.oak` unless includeTests) and, when includeAsm is true,
// `*.oakasm` files.
func ListSourceDir(dir string, includeAsm, includeTests bool) ([]string, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, err
	}
	var names []string
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || strings.HasPrefix(name, ".") {
			continue
		}
		if strings.HasSuffix(name, ".oak") {
			if strings.HasSuffix(name, "_test.oak") && !includeTests {
				continue
			}
			names = append(names, name)
		} else if includeAsm && strings.HasSuffix(name, ".oakasm") {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	return names, nil
}

// CaptureEnv snapshots the named environment variables in sorted name order,
// distinguishing unset variables from empty ones.
func CaptureEnv(names []string) []FrontendEnv {
	sorted := append([]string(nil), names...)
	sort.Strings(sorted)
	sorted = slices.Compact(sorted)
	out := make([]FrontendEnv, 0, len(sorted))
	for _, name := range sorted {
		val, set := os.LookupEnv(name)
		out = append(out, FrontendEnv{Name: name, Set: set, Value: val})
	}
	return out
}

// CaptureEnvPrefix snapshots every currently set environment variable whose
// name starts with prefix, sorted by name.
func CaptureEnvPrefix(prefix string) []FrontendEnv {
	values := map[string]string{}
	for _, entry := range os.Environ() {
		if name, val, ok := strings.Cut(entry, "="); ok && strings.HasPrefix(name, prefix) {
			values[name] = val
		}
	}
	if len(values) == 0 {
		return nil
	}
	names := make([]string, 0, len(values))
	for name := range values {
		names = append(names, name)
	}
	sort.Strings(names)
	out := make([]FrontendEnv, 0, len(names))
	for _, name := range names {
		out = append(out, FrontendEnv{Name: name, Set: true, Value: values[name]})
	}
	return out
}

// VerifyFrontend checks every condition in m against the current file system,
// environment, and artifact cache. It fails closed on any mismatch or error
// and returns the verified cached executable path when everything matches.
func VerifyFrontend(m *FrontendManifest, expectedEnvNames []string, measuredPrefix string, verifyCachedModule func(FrontendCachedModule) bool) (string, bool) {
	if m == nil || m.Version != FrontendManifestVersion || !validDigest(m.Key) || !validDigest(m.ExeKey) || len(m.Inputs) == 0 {
		return "", false
	}
	// Verify tracked environment variables match exactly.
	if !slices.Equal(CaptureEnv(expectedEnvNames), m.Env) {
		return "", false
	}
	if measuredPrefix != "" && !slices.Equal(CaptureEnvPrefix(measuredPrefix), m.MeasuredEnv) {
		return "", false
	}
	// Verify no previously absent manifest file appeared.
	for _, p := range m.AbsentFiles {
		if !fileStillAbsent(p) {
			return "", false
		}
	}
	// Verify no nested-module conflict directory gained a .oak source file.
	for _, d := range m.NoSourceDirs {
		if !dirHasNoOakSources(d) {
			return "", false
		}
	}
	// Verify every scanned package directory still holds the exact file list.
	for _, d := range m.Dirs {
		if d.Path == "" {
			return "", false
		}
		if d.RealPath != "" {
			real, err := filepath.EvalSymlinks(d.Path)
			if err != nil || real != d.RealPath {
				return "", false
			}
		}
		files, err := ListSourceDir(d.Path, d.IncludeAsm, d.IncludeTests)
		if err != nil || !slices.Equal(files, d.Files) {
			return "", false
		}
	}
	// Verify every input file's SHA-256 content digest.
	for _, in := range m.Inputs {
		if in.Path == "" || !validDigest(in.SHA256) {
			return "", false
		}
		if in.RealPath != "" {
			real, err := filepath.EvalSymlinks(in.Path)
			if err != nil || real != in.RealPath {
				return "", false
			}
		}
		digest, err := FileDigest(in.Path)
		if err != nil || digest != in.SHA256 {
			return "", false
		}
	}
	// Verify any cached dependency modules from $OAKMODCACHE.
	if len(m.CachedModules) > 0 {
		if verifyCachedModule == nil {
			return "", false
		}
		for _, cm := range m.CachedModules {
			if !verifyCachedModule(cm) {
				return "", false
			}
		}
	}
	// Finally verify the built executable artifact exists and passes integrity.
	binary, ok := Lookup(m.ExeKey)
	if !ok {
		RemoveFrontend(m.Key)
		return "", false
	}
	return binary, true
}

func fileStillAbsent(path string) bool {
	if path == "" {
		return false
	}
	if _, err := os.Lstat(path); err == nil {
		return false
	} else if !errors.Is(err, fs.ErrNotExist) && !isNotDir(err) {
		return false
	}
	if _, err := os.Stat(path); err == nil {
		return false
	} else if !errors.Is(err, fs.ErrNotExist) && !isNotDir(err) {
		return false
	}
	return true
}

func dirHasNoOakSources(dir string) bool {
	if dir == "" {
		return false
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return errors.Is(err, fs.ErrNotExist) || isNotDir(err)
	}
	for _, entry := range entries {
		if !entry.IsDir() && strings.HasSuffix(entry.Name(), ".oak") {
			return false
		}
	}
	return true
}
