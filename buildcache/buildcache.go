// Package buildcache stores compiled executables so `oak build`, `oak run`,
// `oak install`, and `oak test` skip the C compiler when nothing that
// determines the binary has changed (docs/spec/115-tooling.md section 3).
//
// Keys cover emitted C, asm objects, compiler executable contents, flags,
// the environment variables the compiler reads (toolchain.EnvironmentIdentity)
// and host identity. This is a development cache, not hermetic build provenance:
// system headers, libraries and subordinate compiler tools remain external.
// Entries live under $OAKCACHE (default: the user cache directory, `oak/`).
// Digest-verified artifacts are published before an atomic manifest update;
// invalid or legacy entries are misses. OAKCACHE=off disables the cache.
// Storage is assumed not to change between Lookup and the caller's use.
package buildcache

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
	"strconv"
	"sync"

	"github.com/SCKelemen/oak/internal/childproc"
)

// ErrDisabled reports that the cache is turned off.
var ErrDisabled = errors.New("build cache disabled")

// Dir returns the cache directory, or ErrDisabled.
func Dir() (string, error) {
	if explicit := os.Getenv("OAKCACHE"); explicit != "" {
		if explicit == "off" {
			return "", ErrDisabled
		}
		return filepath.Abs(explicit)
	}
	base, err := os.UserCacheDir()
	if err != nil {
		return "", err
	}
	return filepath.Join(base, "oak"), nil
}

// Key hashes the parts that determine a binary, with the host appended.
func Key(parts ...string) string {
	hash := sha256.New()
	for _, part := range parts {
		hash.Write([]byte(strconv.Itoa(len(part))))
		hash.Write([]byte{':'})
		hash.Write([]byte(part))
	}
	hash.Write([]byte(runtime.GOOS + "/" + runtime.GOARCH))
	return hex.EncodeToString(hash.Sum(nil))
}

// CompilerIdentity binds the resolved compiler path to its executable contents.
// Replacements with unchanged size and timestamps still invalidate the cache.
func CompilerIdentity(cc string) (string, error) {
	resolved, err := filepath.EvalSymlinks(cc)
	if err != nil {
		return "", err
	}
	digest, err := FileDigest(resolved)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("%s|sha256:%s", resolved, digest), nil
}

func validDigest(value string) bool {
	b, err := hex.DecodeString(value)
	return err == nil && len(b) == sha256.Size && hex.EncodeToString(b) == value
}

func buildDirPaths(key string) (root, buildDir, shard, path string, err error) {
	if !validDigest(key) {
		return "", "", "", "", errors.New("malformed cache key")
	}
	root, err = Dir()
	if err != nil {
		return "", "", "", "", err
	}
	buildDir = filepath.Join(root, "build")
	shard = filepath.Join(buildDir, key[:2])
	return root, buildDir, shard, filepath.Join(shard, key), nil
}

// entryPath is the base path for a key's manifest and content-named binary.
func entryPath(key string) (string, error) {
	_, _, _, path, err := buildDirPaths(key)
	return path, err
}

type manifest struct {
	Key    string `json:"key"`
	Digest string `json:"sha256"`
}

// ExecutableDigest identifies the compiler running in this process. Every
// candidate of a native build shares that identity.
func ExecutableDigest() (string, error) { return executableDigest() }

var executableDigest = sync.OnceValues(func() (string, error) {
	if runtime.GOOS == "linux" {
		// The process link still names the running image after an upgrade.
		if digest, err := FileDigest("/proc/self/exe"); err == nil {
			return digest, nil
		}
	}
	path, err := os.Executable()
	if err != nil {
		return "", err
	}
	return FileDigest(path)
})

// FileDigest returns the SHA-256 of a regular file.
func FileDigest(path string) (string, error) {
	file, err := os.Open(path)
	if err != nil {
		return "", err
	}
	defer file.Close()
	info, err := file.Stat()
	if err != nil {
		return "", err
	}
	if !info.Mode().IsRegular() {
		return "", errors.New("not a regular file")
	}
	hash := sha256.New()
	if _, err := io.Copy(hash, file); err != nil {
		return "", err
	}
	return hex.EncodeToString(hash.Sum(nil)), nil
}

// Lookup returns only an executable whose digest matches the key's manifest.
// Content names avoid mixed binary/manifest pairs during concurrent Store calls.
// An entry that is not a regular, non-empty file is removed, whatever its
// digest, so the program is compiled again (docs/spec/115-tooling.md
// section 3.1).
func Lookup(key string) (string, bool) {
	root, buildDir, shard, path, err := buildDirPaths(key)
	if err != nil {
		return "", false
	}
	for _, d := range []string{root, buildDir, shard} {
		if err := CheckPrivateDir(d); err != nil {
			return "", false
		}
	}
	data, err := ReadPrivateFile(path + ".json")
	if err != nil {
		return "", false
	}
	var entry manifest
	if json.Unmarshal(data, &entry) != nil || entry.Key != key || !validDigest(entry.Digest) {
		return "", false
	}
	binary := path + "-" + entry.Digest
	if err := CheckArtifact(binary); errors.Is(err, ErrNotRegular) || errors.Is(err, ErrEmpty) {
		// os.Remove does not follow a symbolic link.
		os.Remove(path + ".json")
		os.Remove(binary)
		return "", false
	}
	if err := CheckPrivateFile(binary); err != nil {
		return "", false
	}
	info, err := os.Lstat(binary)
	if err != nil || !info.Mode().IsRegular() || info.Mode().Perm()&0o111 == 0 {
		return "", false
	}
	digest, err := FileDigest(binary)
	if err != nil || digest != entry.Digest {
		return "", false
	}
	return binary, true
}

// Store publishes a complete binary before atomically publishing its manifest.
// A failed or concurrent publication may cause a miss but cannot return a
// partially copied binary. Old content objects are retained until Clean.
// The source is a regular, non-empty file, or nothing is stored
// (ErrNotRegular, ErrEmpty): a build's staging file, never a device.
func Store(key, source string) error {
	root, buildDir, shard, path, err := buildDirPaths(key)
	if err != nil {
		return err
	}
	dirs := []string{root, buildDir, shard}
	for i, d := range dirs {
		if i == 0 {
			err = os.MkdirAll(d, 0o700)
		} else if err = os.Mkdir(d, 0o700); errors.Is(err, fs.ErrExist) {
			err = nil
		}
		if err != nil {
			return err
		}
		if err := CheckPrivateDir(d); err != nil {
			return err
		}
	}
	// Recorded as scratch where it is made: a command that a signal ends
	// while the copy below is under way does not return from here
	// (internal/childproc).
	work, removeWork, err := childproc.MkdirScratch(shard, ".entry-")
	if err != nil {
		return err
	}
	defer removeWork()
	staging := filepath.Join(work, "binary")
	if err := Copy(source, staging); err != nil {
		return err
	}
	if err := os.Chmod(staging, 0o700); err != nil {
		return err
	}
	digest, err := FileDigest(staging)
	if err != nil {
		return err
	}
	binary := path + "-" + digest
	if err := os.Rename(staging, binary); err != nil {
		return err
	}
	data, err := json.Marshal(manifest{Key: key, Digest: digest})
	if err != nil {
		return err
	}
	stagedManifest := filepath.Join(work, "manifest.json")
	if err := os.WriteFile(stagedManifest, data, 0o600); err != nil {
		return err
	}
	return os.Rename(stagedManifest, path+".json")
}

// Copy copies an executable to destination (mode 0755), through a temporary
// file in the destination's directory. It serves destinations the build
// owns; Deliver writes an output path a user named.
func Copy(source, destination string) error {
	temp, err := os.CreateTemp(filepath.Dir(destination), "."+filepath.Base(destination)+".*")
	if err != nil {
		return err
	}
	tempPath := temp.Name()
	if err := copyInto(source, temp); err != nil {
		temp.Close()
		os.Remove(tempPath)
		return err
	}
	if err := temp.Close(); err != nil {
		os.Remove(tempPath)
		return err
	}
	if err := os.Chmod(tempPath, 0o755); err != nil {
		os.Remove(tempPath)
		return err
	}
	if err := os.Rename(tempPath, destination); err != nil {
		os.Remove(tempPath)
		return err
	}
	return nil
}

func copyInto(source string, destination *os.File) error {
	in, err := openArtifact(source)
	if err != nil {
		return err
	}
	defer in.Close()
	_, err = io.Copy(destination, in)
	return err
}

// Clean removes the cache's build entries. It touches only the resolved
// cache directory's `build` subdirectory.
func Clean() (string, error) {
	dir, err := Dir()
	if err != nil {
		return "", err
	}
	build := filepath.Join(dir, "build")
	if info, err := os.Stat(build); err != nil || !info.IsDir() {
		return build, nil
	}
	return build, os.RemoveAll(build)
}
