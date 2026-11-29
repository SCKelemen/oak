package buildcache

import (
	"encoding/json"
	"errors"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
)

func writeFile(t *testing.T, path, content string, perm os.FileMode) string {
	t.Helper()
	if err := os.WriteFile(path, []byte(content), perm); err != nil {
		t.Fatal(err)
	}
	return path
}

// wantEntries fails unless dir holds exactly the named entries: a delivery
// leaves no temporary file behind.
func wantEntries(t *testing.T, dir string, names ...string) {
	t.Helper()
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	var found []string
	for _, entry := range entries {
		found = append(found, entry.Name())
	}
	if strings.Join(found, " ") != strings.Join(names, " ") {
		t.Fatalf("%s holds %q, want %q", dir, found, names)
	}
}

func TestCheckArtifact(t *testing.T) {
	dir := t.TempDir()
	good := writeFile(t, filepath.Join(dir, "good"), "executable", 0o755)
	empty := writeFile(t, filepath.Join(dir, "empty"), "", 0o755)
	link := filepath.Join(dir, "link")
	if err := os.Symlink(good, link); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		path string
		want error
	}{
		{good, nil},
		{filepath.Join(dir, "missing"), fs.ErrNotExist},
		{empty, ErrEmpty},
		{dir, ErrNotRegular},
		{link, ErrNotRegular},
	} {
		if err := CheckArtifact(tc.path); !errors.Is(err, tc.want) {
			t.Errorf("CheckArtifact(%s) = %v, want %v", filepath.Base(tc.path), err, tc.want)
		}
	}
}

// An entry is stored only from a regular, non-empty file, so a compiler
// that wrote nothing, or something else, leaves no entry to hit.
func TestStoreRefusesWhatIsNotAnExecutable(t *testing.T) {
	t.Setenv("OAKCACHE", t.TempDir())
	dir := t.TempDir()
	good := writeFile(t, filepath.Join(dir, "good"), "executable", 0o755)
	link := filepath.Join(dir, "link")
	if err := os.Symlink(good, link); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		source string
		want   error
	}{
		{filepath.Join(dir, "missing"), fs.ErrNotExist},
		{writeFile(t, filepath.Join(dir, "empty"), "", 0o755), ErrEmpty},
		{dir, ErrNotRegular},
		{link, ErrNotRegular},
	} {
		key := Key(tc.source)
		if err := Store(key, tc.source); !errors.Is(err, tc.want) {
			t.Errorf("Store(%s) = %v, want %v", filepath.Base(tc.source), err, tc.want)
		}
		if got, ok := Lookup(key); ok {
			t.Errorf("Store(%s) left an entry: %s", filepath.Base(tc.source), got)
		}
		path, err := entryPath(key)
		if err != nil {
			t.Fatal(err)
		}
		wantEntries(t, filepath.Dir(path))
	}
}

// An entry that is not a regular, non-empty file is removed by the lookup
// that finds it, whatever its digest: "empty" is the entry a build to
// /dev/null used to store, whose manifest names the digest of no bytes.
func TestLookupRemovesEntryThatIsNotAnExecutable(t *testing.T) {
	for _, fault := range []string{"empty", "symlink", "directory"} {
		t.Run(fault, func(t *testing.T) {
			t.Setenv("OAKCACHE", t.TempDir())
			key := Key("inputs")
			source := writeFile(t, filepath.Join(t.TempDir(), "source"), "original executable", 0o700)
			check := func(err error) {
				t.Helper()
				if err != nil {
					t.Fatal(err)
				}
			}
			check(Store(key, source))
			binary, ok := Lookup(key)
			if !ok {
				t.Fatal("new entry missed")
			}
			path, err := entryPath(key)
			check(err)
			switch fault {
			case "empty":
				nothing := writeFile(t, filepath.Join(t.TempDir(), "nothing"), "", 0o755)
				digest, err := FileDigest(nothing)
				check(err)
				binary = path + "-" + digest
				writeFile(t, binary, "", 0o755)
				data, err := json.Marshal(manifest{Key: key, Digest: digest})
				check(err)
				writeFile(t, path+".json", string(data), 0o600)
			case "symlink":
				check(os.Remove(binary))
				check(os.Symlink(source, binary))
			case "directory":
				check(os.Remove(binary))
				check(os.Mkdir(binary, 0o755))
			}
			if got, ok := Lookup(key); ok || got != "" {
				t.Fatalf("invalid entry accepted: %q", got)
			}
			for _, name := range []string{binary, path + ".json"} {
				if _, err := os.Lstat(name); !errors.Is(err, fs.ErrNotExist) {
					t.Errorf("%s was not removed: %v", filepath.Base(name), err)
				}
			}
			// Removing a link never reaches what it points to.
			if data, err := os.ReadFile(source); err != nil || string(data) != "original executable" {
				t.Fatalf("the source changed: %q, %v", data, err)
			}
			check(Store(key, source))
			restored, ok := Lookup(key)
			if !ok {
				t.Fatal("replacement missed")
			}
			if data, err := os.ReadFile(restored); err != nil || string(data) != "original executable" {
				t.Fatalf("wrong replacement %q, %v", data, err)
			}
		})
	}
}

// Deliver replaces a regular path by rename: a file open before the
// delivery keeps the old bytes, a symbolic link is itself replaced and its
// target left alone, and nothing else is left in the directory.
func TestDeliverReplacesTheOutput(t *testing.T) {
	dir := t.TempDir()
	source := writeFile(t, filepath.Join(t.TempDir(), "staged"), "new executable", 0o700)
	output := writeFile(t, filepath.Join(dir, "app"), "old executable", 0o755)
	old, err := os.Open(output)
	if err != nil {
		t.Fatal(err)
	}
	defer old.Close()
	if err := Deliver(source, output, 0o777); err != nil {
		t.Fatal(err)
	}
	if data, err := os.ReadFile(output); err != nil || string(data) != "new executable" {
		t.Fatalf("delivered %q, %v", data, err)
	}
	before := make([]byte, 64)
	if n, _ := old.Read(before); string(before[:n]) != "old executable" {
		t.Fatalf("the old file was written in place: %q", before[:n])
	}
	if err := Deliver(source, filepath.Join(dir, "fresh"), 0o777); err != nil {
		t.Fatal(err)
	}
	target := writeFile(t, filepath.Join(dir, "target"), "linked file", 0o644)
	link, dangling := filepath.Join(dir, "link"), filepath.Join(dir, "dangling")
	if err := os.Symlink(target, link); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(filepath.Join(dir, "nowhere"), dangling); err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{link, dangling} {
		if err := Deliver(source, name, 0o777); err != nil {
			t.Fatal(err)
		}
		if info, err := os.Lstat(name); err != nil || !info.Mode().IsRegular() {
			t.Fatalf("%s must be replaced by a regular file: %v", filepath.Base(name), err)
		}
	}
	if data, err := os.ReadFile(target); err != nil || string(data) != "linked file" {
		t.Fatalf("delivery wrote through a link to a regular file: %q, %v", data, err)
	}
	wantEntries(t, dir, "app", "dangling", "fresh", "link", "target")
}

// A delivery that fails leaves what was at the destination, leaves nothing
// beside it, and names the destination rather than a temporary path.
func TestDeliverFailureLeavesTheOutput(t *testing.T) {
	dir := t.TempDir()
	staging := t.TempDir()
	good := writeFile(t, filepath.Join(staging, "good"), "new executable", 0o700)
	link := filepath.Join(staging, "link")
	if err := os.Symlink(good, link); err != nil {
		t.Fatal(err)
	}
	output := writeFile(t, filepath.Join(dir, "app"), "old executable", 0o755)
	for _, tc := range []struct {
		source string
		want   error
	}{
		{filepath.Join(staging, "missing"), fs.ErrNotExist},
		{writeFile(t, filepath.Join(staging, "empty"), "", 0o755), ErrEmpty},
		{staging, ErrNotRegular},
		{link, ErrNotRegular},
	} {
		if err := Deliver(tc.source, output, 0o777); !errors.Is(err, tc.want) {
			t.Errorf("Deliver(%s) = %v, want %v", filepath.Base(tc.source), err, tc.want)
		}
	}
	if data, err := os.ReadFile(output); err != nil || string(data) != "old executable" {
		t.Fatalf("a failed delivery changed the output: %q, %v", data, err)
	}
	wantEntries(t, dir, "app")
	sub := filepath.Join(dir, "sub")
	if err := os.Mkdir(sub, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := Deliver(good, sub, 0o777); err == nil || err.Error() != sub+" is a directory" {
		t.Fatalf("delivery to a directory: %v", err)
	}
	wantEntries(t, sub)
	absent := filepath.Join(dir, "absent", "app")
	err := Deliver(good, absent, 0o777)
	if !errors.Is(err, fs.ErrNotExist) {
		t.Fatalf("delivery into a missing directory: %v", err)
	}
	if cause, named := strings.CutPrefix(err.Error(), absent+": "); !named || strings.Contains(cause, ".oak-") {
		t.Fatalf("the error must name the destination and no temporary file: %v", err)
	}
	wantEntries(t, dir, "app", "sub")
}

// Builds that deliver one output at once never expose a partial file.
func TestDeliverConcurrently(t *testing.T) {
	dir := t.TempDir()
	output := filepath.Join(dir, "app")
	valid := map[string]bool{}
	sources := make([]string, 4)
	for i := range sources {
		content := strings.Repeat(string(rune('a'+i)), 1<<16)
		valid[content] = true
		sources[i] = writeFile(t, filepath.Join(t.TempDir(), "staged"), content, 0o700)
	}
	if err := Deliver(sources[0], output, 0o777); err != nil {
		t.Fatal(err)
	}
	done := make(chan struct{})
	var readers, writers sync.WaitGroup
	readers.Go(func() {
		for {
			select {
			case <-done:
				return
			default:
			}
			if data, err := os.ReadFile(output); err != nil || !valid[string(data)] {
				t.Errorf("partial output: %v, %d bytes", err, len(data))
				return
			}
		}
	})
	for _, source := range sources {
		writers.Go(func() {
			for range 25 {
				if err := Deliver(source, output, 0o777); err != nil {
					t.Error(err)
					return
				}
			}
		})
	}
	writers.Wait()
	close(done)
	readers.Wait()
	wantEntries(t, dir, "app")
}
