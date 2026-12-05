package testrunner

import (
	"context"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/internal/childproc"
)

// SplitMix64's transition is fixed by engineVersion, independent of Go's
// evolving math/rand implementations and of worker/test discovery ordering.
type random struct{ state uint64 }

func (r *random) next() uint64 {
	r.state += 0x9e3779b97f4a7c15
	z := r.state
	z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9
	z = (z ^ (z >> 27)) * 0x94d049bb133111eb
	return z ^ (z >> 31)
}
func randomFor(seed uint64, name string, attempt int) random {
	sum := sha256.Sum256([]byte(name))
	return random{state: seed ^ binary.LittleEndian.Uint64(sum[:8]) ^ uint64(attempt)*0x9e3779b97f4a7c15}
}
func generate(r *random, attempt, max int) []byte {
	if attempt == 0 || max == 0 {
		return nil
	}
	if attempt <= 3 {
		out := make([]byte, max)
		for i := range out {
			if attempt == 2 {
				out[i] = 255
			}
			if attempt == 3 {
				out[i] = byte(i)
			}
		}
		return out
	}
	out := make([]byte, int(r.next()%uint64(max+1)))
	for i := range out {
		out[i] = byte(r.next())
	}
	return out
}
func mutate(r *random, seeds [][]byte, max int) []byte {
	input := append([]byte(nil), seeds[int(r.next()%uint64(len(seeds)))]...)
	if max == 0 {
		return nil
	}
	switch r.next() % 5 {
	case 0:
		if len(input) < max {
			i := int(r.next() % uint64(len(input)+1))
			input = append(input, 0)
			copy(input[i+1:], input[i:])
			input[i] = byte(r.next())
		}
	case 1:
		if len(input) > 0 {
			i := int(r.next() % uint64(len(input)))
			input = append(input[:i], input[i+1:]...)
		}
	case 2:
		if len(input) > 0 {
			i := int(r.next() % uint64(len(input)))
			input[i] ^= 1 << (r.next() % 8)
		}
	case 3:
		if len(input) > 0 {
			input[int(r.next()%uint64(len(input)))] = byte(r.next())
		}
	case 4:
		return generate(r, 4, max)
	}
	return input
}

// Minimize accepts only candidates preserving the caller's failure signature.
// It first deletes chunks, then reduces bytes. Every accepted candidate is
// strictly smaller by (length, lexicographic bytes), so reduction terminates.
// It is budgeted minimization, not a promise of a globally minimal example.
func Minimize(ctx context.Context, input []byte, budget int, fails func([]byte) bool) []byte {
	best := append([]byte(nil), input...)
	try := func(candidate []byte) bool {
		if budget <= 0 || ctx.Err() != nil {
			return false
		}
		budget--
		if fails(candidate) {
			best = append([]byte(nil), candidate...)
			return true
		}
		return false
	}
	for chunk := len(best); chunk > 0 && budget > 0 && ctx.Err() == nil; chunk /= 2 {
		for start := 0; start+chunk <= len(best) && budget > 0 && ctx.Err() == nil; {
			candidate := append(append([]byte(nil), best[:start]...), best[start+chunk:]...)
			if !try(candidate) {
				start += chunk
			}
		}
	}
	for i := 0; i < len(best) && budget > 0 && ctx.Err() == nil; i++ {
		original := best[i]
		if original == 0 {
			continue
		}
		candidate := append([]byte(nil), best...)
		candidate[i] = 0
		if try(candidate) {
			continue
		}
		for step := int(original) / 2; step > 0 && budget > 0 && ctx.Err() == nil; step /= 2 {
			for int(best[i]) >= step && budget > 0 && ctx.Err() == nil {
				candidate = append([]byte(nil), best...)
				candidate[i] -= byte(step)
				if !try(candidate) {
					break
				}
			}
		}
	}
	return best
}

type Artifact struct {
	InputFormat    string       `json:"input_format,omitempty"`
	TraceVersion   int          `json:"trace_version,omitempty"`
	Trace          []TraceEvent `json:"trace,omitempty"`
	TraceTruncated bool         `json:"trace_truncated,omitempty"`
	TimeoutNanos   int64        `json:"timeout_nanos"`
	Version        int          `json:"version"`
	Engine         string       `json:"engine"`
	Test           string       `json:"test"`
	Kind           string       `json:"kind"`
	Build          string       `json:"build"`
	Seed           uint64       `json:"seed"`
	Attempt        int          `json:"attempt"`
	MaxBytes       int          `json:"max_bytes"`
	Sanitize       bool         `json:"sanitize"`
	// Sanitizers names a set other than the default (sanitizerRecord).
	Sanitizers string `json:"sanitizers,omitempty"`
	Signature  string `json:"signature"`
	// Row names the failing row of a table target; empty for other kinds.
	Row   string `json:"row,omitempty"`
	Input []byte `json:"input"` // JSON base64, including arbitrary invalid UTF-8.
	// A selected table can raise native capacity above the generation limit.
	HarnessMaxBytes int `json:"harness_max_bytes,omitempty"`
}

// tableRow is one input of a table target: the bytes of one file under
// testdata/oak/<Test>/rows, identified by its file name.
type tableRow struct {
	name string
	data []byte
}

// loadRows reads a table target's rows in file-name order
// (docs/spec/110-testing.md, "Table targets"). Directories and dotfiles are
// skipped; a row larger than the input limit is an error rather than a
// silently truncated case, and a target without rows is an error rather
// than a vacuous pass.
// tableRowLimit is the byte limit of a table target's rows: the run's
// --max-bytes, or the target's own limit when testdata/oak/<Test>/max_bytes
// holds a decimal byte count (docs/spec/110-testing.md, "Table targets";
// the dbs pilot's round-five item 14). A row is data the author wrote, so
// a target whose rows are wire frames may say how large they get without
// widening every generated input of the package.
func tableRowLimit(pkg Package, test Test, max int) int {
	data, err := os.ReadFile(filepath.Join(corpusDir(pkg, test), "max_bytes"))
	if err != nil {
		return max
	}
	limit, err := strconv.Atoi(strings.TrimSpace(string(data)))
	if err != nil || limit <= 0 || limit > 1<<20 {
		return max
	}
	return limit
}

// packageInputLimit is the largest input the package's harness must
// accept: the run's --max-bytes, raised to every table target's own limit.
func packageInputLimit(pkg Package, max int) int {
	limit := max
	for _, test := range pkg.Tests {
		if test.Kind == "table" {
			limit = maxInt(limit, tableRowLimit(pkg, test, max))
		}
	}
	return limit
}

func maxInt(a, b int) int {
	if a > b {
		return a
	}
	return b
}

func loadRows(pkg Package, test Test, max int) ([]tableRow, error) {
	dir := filepath.Join(corpusDir(pkg, test), "rows")
	entries, err := os.ReadDir(dir)
	if os.IsNotExist(err) {
		return nil, fmt.Errorf("table target %s has no rows: expected files under %s", test.Name, dir)
	}
	if err != nil {
		return nil, err
	}
	var rows []tableRow
	for _, entry := range entries {
		if entry.IsDir() || strings.HasPrefix(entry.Name(), ".") {
			continue
		}
		path := filepath.Join(dir, entry.Name())
		f, err := os.Open(path)
		if err != nil {
			return nil, err
		}
		data, err := io.ReadAll(io.LimitReader(f, int64(max)+1))
		f.Close()
		if err != nil {
			return nil, err
		}
		if len(data) > max {
			return nil, fmt.Errorf("row %s exceeds the input limit of %d bytes", path, max)
		}
		rows = append(rows, tableRow{name: entry.Name(), data: data})
	}
	if len(rows) == 0 {
		return nil, fmt.Errorf("table target %s has no rows: expected files under %s", test.Name, dir)
	}
	return rows, nil
}

func readArtifact(path string, max int) (Artifact, error) {
	var a Artifact
	f, err := os.Open(path)
	if err != nil {
		return a, err
	}
	defer f.Close()
	data, err := io.ReadAll(io.LimitReader(f, int64(max)*2+65537))
	if err != nil {
		return a, err
	}
	if len(data) > max*2+65536 {
		return a, fmt.Errorf("oversized replay artifact %s", path)
	}
	decoder := json.NewDecoder(strings.NewReader(string(data)))
	decoder.DisallowUnknownFields()
	if err := decoder.Decode(&a); err != nil {
		return a, fmt.Errorf("%s: %w", path, err)
	}
	var extra any
	if err := decoder.Decode(&extra); err != io.EOF {
		return a, fmt.Errorf("trailing data in %s", path)
	}
	if a.HarnessMaxBytes != 0 && (a.HarnessMaxBytes <= a.MaxBytes || a.HarnessMaxBytes > 1<<20) {
		return a, fmt.Errorf("invalid harness input limit in %s", path)
	}
	inputLimit := a.MaxBytes
	if a.Kind == "table" && a.Row != "" {
		// Older table artifacts record only the generation limit. The caller
		// still bounds the read and exact replay checks the original build.
		inputLimit = a.HarnessMaxBytes
		if inputLimit == 0 {
			inputLimit = max
		}
	}
	if a.TimeoutNanos <= 0 || a.Version != 1 || a.Engine != engineVersion || !cIdentifier.MatchString(a.Test) || testKind(a.Test) == "" || a.Kind != testKind(a.Test) || len(a.Input) > inputLimit || len(a.Input) > max || a.MaxBytes < 0 || a.MaxBytes > 1<<20 || len(a.Build) != 64 || a.Signature == "" {
		return a, fmt.Errorf("invalid or unsupported replay artifact %s", path)
	}
	if _, err := hex.DecodeString(a.Build); err != nil {
		return a, fmt.Errorf("invalid build fingerprint in %s", path)
	}
	if a.InputFormat != "" && (a.InputFormat != commandFormat || len(a.Input)%commandWidth != 0 || len(a.Input)/commandWidth > commandLimit) {
		return a, fmt.Errorf("invalid command input format in %s", path)
	}
	if a.TraceVersion != 0 && a.TraceVersion != traceVersion || len(a.Trace) > traceLimit || a.TraceTruncated && len(a.Trace) != traceLimit || a.TraceVersion == 0 && (len(a.Trace) != 0 || a.TraceTruncated) {
		return a, fmt.Errorf("invalid or unsupported trace in %s", path)
	}
	return a, nil
}
func corpusDir(pkg Package, test Test) string {
	return filepath.Join(pkg.Dir, "testdata", "oak", test.Name)
}
func saveArtifact(pkg Package, test Test, a Artifact) (string, error) {
	data, err := json.MarshalIndent(a, "", "  ")
	if err != nil {
		return "", err
	}
	data = append(data, '\n')
	sum := sha256.Sum256(data)
	dir := corpusDir(pkg, test)
	if err := os.MkdirAll(dir, 0755); err != nil {
		return "", err
	}
	path := filepath.Join(dir, hex.EncodeToString(sum[:16])+".json")
	// The temporary file is scratch, and goes with the command however
	// the command ends (internal/childproc). The artifact it is renamed to
	// is not: it is written beside the sources on purpose, to be replayed
	// and kept, and a command that a signal ends leaves every artifact it
	// had recorded.
	f, removeTemp, err := childproc.CreateScratch(dir, ".pending-*")
	if err != nil {
		return "", err
	}
	defer removeTemp()
	temp := f.Name()
	if _, err := f.Write(data); err != nil {
		f.Close()
		return "", err
	}
	if err := f.Close(); err != nil {
		return "", err
	}
	if err := os.Rename(temp, path); err != nil {
		return "", err
	}
	return path, nil
}
func loadCorpus(pkg Package, test Test, max int) ([][]byte, error) {
	entries, err := os.ReadDir(corpusDir(pkg, test))
	if os.IsNotExist(err) {
		return nil, nil
	}
	if err != nil {
		return nil, err
	}
	var inputs [][]byte
	for _, entry := range entries {
		if entry.IsDir() || strings.HasPrefix(entry.Name(), ".") {
			continue
		}
		path := filepath.Join(corpusDir(pkg, test), entry.Name())
		switch filepath.Ext(entry.Name()) {
		case ".json":
			a, err := readArtifact(path, max)
			if err != nil {
				return nil, err
			}
			expectedFormat := ""
			if test.Generator != "" {
				expectedFormat = commandFormat
			}
			if a.Test != test.Name || a.Kind != test.Kind || a.InputFormat != expectedFormat {
				return nil, fmt.Errorf("corpus identity mismatch: %s", path)
			}
			inputs = append(inputs, a.Input)
		case ".bin":
			f, err := os.Open(path)
			if err != nil {
				return nil, err
			}
			data, err := io.ReadAll(io.LimitReader(f, int64(max)+1))
			f.Close()
			if err != nil {
				return nil, err
			}
			if len(data) > max {
				return nil, fmt.Errorf("corpus input exceeds --max-bytes: %s", path)
			}
			inputs = append(inputs, data)
		}
	}
	// ReadDir already sorts names; explicitly deduplicate by bytes, not build ID.
	seen := map[string]bool{}
	var result [][]byte
	for _, input := range inputs {
		if !seen[string(input)] {
			result = append(result, input)
			seen[string(input)] = true
		}
	}
	sort.Slice(result, func(i, j int) bool { return string(result[i]) < string(result[j]) })
	return result, nil
}
