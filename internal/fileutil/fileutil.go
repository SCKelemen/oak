// Package fileutil holds the file operations the oak commands share.
package fileutil

import (
	"os"
	"path/filepath"
)

// Replace writes text over path through a temporary file in the same
// directory and a rename, so a reader never sees a partial file (`oak fmt
// --write`, `oak mod edit`).
func Replace(path, text string) error {
	temp, err := os.CreateTemp(filepath.Dir(path), "."+filepath.Base(path)+".*")
	if err != nil {
		return err
	}
	tempPath := temp.Name()
	if _, err := temp.WriteString(text); err != nil {
		temp.Close()
		os.Remove(tempPath)
		return err
	}
	if err := temp.Close(); err != nil {
		os.Remove(tempPath)
		return err
	}
	if err := os.Rename(tempPath, path); err != nil {
		os.Remove(tempPath)
		return err
	}
	return nil
}
