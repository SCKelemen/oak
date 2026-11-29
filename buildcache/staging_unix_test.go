//go:build unix

package buildcache

import (
	"errors"
	"os"
	"path/filepath"
	"syscall"
	"testing"
	"time"
)

// A delivered file has the mode the C toolchain gives its own output under
// the process's umask, whatever mode the staged file or cache entry has.
func TestDeliverAppliesUmask(t *testing.T) {
	saved := syscall.Umask(0o022)
	t.Cleanup(func() { syscall.Umask(saved) })
	dir := t.TempDir()
	source := writeFile(t, filepath.Join(t.TempDir(), "entry"), "executable", 0o755)
	output := filepath.Join(dir, "app")
	for _, mask := range []int{0o022, 0o077, 0o027, 0o002} {
		for _, perm := range []os.FileMode{0o777, 0o666} {
			syscall.Umask(mask)
			if err := Deliver(source, output, perm); err != nil {
				t.Fatal(err)
			}
			info, err := os.Stat(output)
			if err != nil {
				t.Fatal(err)
			}
			if want := perm &^ os.FileMode(mask); info.Mode().Perm() != want {
				t.Errorf("perm %04o under umask %04o: mode %04o, want %04o", perm, mask, info.Mode().Perm(), want)
			}
		}
	}
	wantEntries(t, dir, "app")
}

// A device or a FIFO is written through, never replaced by a file; a device
// is not something to store an entry from.
func TestDeliverWritesThroughWhatIsNotAFile(t *testing.T) {
	source := writeFile(t, filepath.Join(t.TempDir(), "staged"), "executable", 0o700)
	device := func() bool {
		info, err := os.Stat(os.DevNull)
		return err == nil && info.Mode()&os.ModeCharDevice != 0
	}
	if !device() {
		t.Skip("no null device")
	}
	if err := Deliver(source, os.DevNull, 0o777); err != nil {
		t.Fatal(err)
	}
	if !device() {
		t.Fatal("the null device was replaced")
	}
	t.Setenv("OAKCACHE", t.TempDir())
	if err := Store(Key("device"), os.DevNull); !errors.Is(err, ErrNotRegular) {
		t.Fatalf("Store from the null device = %v, want %v", err, ErrNotRegular)
	}
	dir := t.TempDir()
	fifo := filepath.Join(dir, "fifo")
	if err := syscall.Mkfifo(fifo, 0o600); err != nil {
		t.Skipf("no FIFO: %v", err)
	}
	read := make(chan string, 1)
	go func() {
		data, err := os.ReadFile(fifo)
		if err != nil {
			data = []byte(err.Error())
		}
		read <- string(data)
	}()
	if err := Deliver(source, fifo, 0o777); err != nil {
		t.Fatal(err)
	}
	if info, err := os.Lstat(fifo); err != nil || info.Mode()&os.ModeNamedPipe == 0 {
		t.Fatalf("the FIFO was replaced: %v", err)
	}
	select {
	case got := <-read:
		if got != "executable" {
			t.Fatalf("the FIFO's reader got %q", got)
		}
	case <-time.After(30 * time.Second):
		t.Fatal("the FIFO's reader got nothing")
	}
	wantEntries(t, dir, "fifo")
}
