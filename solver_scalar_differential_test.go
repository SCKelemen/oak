package main

import (
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"
	"time"
)

// The oracle uses masked host integers and enumerates every input. Oak
// supplies neither the evaluation of a case nor the expected verdict.
// Set OAK_PROOF_SCALAR_BATCHES and OAK_PROOF_SCALAR_SEED for a longer run.
type scalarOracleTerm struct {
	text string
	run  func(int, int) int
}

type scalarOracleType struct {
	name   string
	width  int
	signed bool
}

func (s scalarOracleType) mask() int { return (1 << s.width) - 1 }

func (s scalarOracleType) integer(bits int) int {
	bits &= s.mask()
	if s.signed && bits&(1<<(s.width-1)) != 0 {
		return bits - (1 << s.width)
	}
	return bits
}

func (s scalarOracleType) literal(bits int) scalarOracleTerm {
	bits &= s.mask()
	return scalarOracleTerm{fmt.Sprintf("%s(%d)", s.name, s.integer(bits)), func(int, int) int { return bits }}
}

func (s scalarOracleType) operation(op string, left, right scalarOracleTerm) scalarOracleTerm {
	return scalarOracleTerm{"(" + left.text + " " + op + " " + right.text + ")", func(x, y int) int {
		a, b := left.run(x, y), right.run(x, y)
		switch op {
		case "+":
			return (a + b) & s.mask()
		case "-":
			return (a - b) & s.mask()
		case "*":
			return (a * b) & s.mask()
		case "^":
			return a ^ b
		case "&":
			return a & b
		case "|":
			return a | b
		case "<<":
			return (a << b) & s.mask()
		case ">>":
			return (s.integer(a) >> b) & s.mask()
		case "/":
			return (s.integer(a) / s.integer(b)) & s.mask()
		case "%":
			return (s.integer(a) % s.integer(b)) & s.mask()
		}
		panic(op)
	}}
}

type scalarOracleLaw struct {
	name, code string
	typ        scalarOracleType
	binary     bool
	holds      func(int, int) bool
	first      [2]int
	falseCases int
}

func scalarOracleBatch(seed int64) []scalarOracleLaw {
	rng := rand.New(rand.NewSource(seed))
	var laws []scalarOracleLaw
	for i := 0; i < 16; i++ {
		ty := []scalarOracleType{{"u8", 8, false}, {"i8", 8, true}, {"u16", 16, false}, {"i16", 16, true}}[i%4]
		binary := ty.width == 8 && i%8 < 4
		x := scalarOracleTerm{"x", func(x, y int) int { return x }}
		y := ty.literal(rng.Intn(ty.mask() + 1))
		if binary {
			y = scalarOracleTerm{"y", func(x, y int) int { return y }}
		}
		term := x
		for depth := 0; depth < 3; depth++ {
			ops := []string{"+", "-", "*", "^", "&", "|", "<<", ">>", "/", "%"}
			if ty.signed {
				ops = []string{"+", "-", "*", "/", "%"}
			}
			op := ops[rng.Intn(len(ops))]
			rhs := y
			switch op {
			case "<<", ">>":
				rhs = ty.literal(rng.Intn(ty.width))
			case "/", "%":
				rhs = ty.literal(2 + rng.Intn(7))
			default:
				if depth != 0 {
					rhs = ty.literal(rng.Intn(ty.mask() + 1))
				}
			}
			term = ty.operation(op, term, rhs)
		}
		left, right := term, x
		relation := "=="
		k := ty.literal(1 + rng.Intn(31))
		switch i / 4 {
		case 0:
			left = ty.operation("-", ty.operation("+", term, k), k)
			right = term
		case 1:
			if ty.signed {
				left, right = ty.operation("+", term, k), ty.operation("+", k, term)
			} else {
				left = ty.operation("^", ty.operation("^", term, k), k)
				right = term
			}
		case 2:
			left = ty.operation("+", term, k)
			right = term
			relation = "<="
		case 3:
			right = y
			relation = "!="
		}
		holds := func(x, y int) bool {
			a, b := ty.integer(left.run(x, y)), ty.integer(right.run(x, y))
			switch relation {
			case "==":
				return a == b
			case "!=":
				return a != b
			default:
				return a <= b
			}
		}
		params := "x: " + ty.name
		if binary {
			params += ", y: " + ty.name
		}
		name := fmt.Sprintf("claim%d", i)
		law := scalarOracleLaw{name: name, code: fmt.Sprintf("%s: theorem (%s) = %s %s %s\n", name, params, left.text, relation, right.text), typ: ty, binary: binary, holds: holds}
		ys := 1
		if binary {
			ys = ty.mask() + 1
		}
		for xbits := 0; xbits <= ty.mask(); xbits++ {
			for ybits := 0; ybits < ys; ybits++ {
				if !holds(xbits, ybits) {
					if law.falseCases == 0 {
						law.first = [2]int{ty.integer(xbits), ty.integer(ybits)}
					}
					law.falseCases++
				}
			}
		}
		laws = append(laws, law)
	}
	// Total for every byte, but the symbolic rungs can decline the
	// data-dependent iteration. A bounded solver must preserve unknown.
	laws = append(laws, scalarOracleLaw{name: "loop_identity", code: "loop_identity: theorem (x: u8) { n: u8 = 0; while n < x { n = n + u8(1) }; n == x }\n", typ: scalarOracleType{"u8", 8, false}, holds: func(x, _ int) bool {
		n := 0
		for n < x {
			n++
		}
		return n == x
	}})
	loop := &laws[len(laws)-1]
	for x := 0; x < 256; x++ {
		if !loop.holds(x, 0) {
			loop.falseCases++
		}
	}
	return laws
}

var scalarProofRow = regexp.MustCompile(`(?m)^(decided|refuted|open)\s+(\w+): (.*)$`)
var scalarAssignment = regexp.MustCompile(`\b([xy])\s*=\s*(-?\d+)\b`)

func TestScalarProofDifferential(t *testing.T) {
	batches, seed := 1, int64(413)
	if value := os.Getenv("OAK_PROOF_SCALAR_BATCHES"); value != "" {
		n, err := strconv.Atoi(value)
		if err != nil || n < 1 {
			t.Fatalf("batches %q", value)
		}
		batches = n
	}
	if value := os.Getenv("OAK_PROOF_SCALAR_SEED"); value != "" {
		var err error
		seed, err = strconv.ParseInt(value, 10, 64)
		if err != nil {
			t.Fatal(err)
		}
	}
	modes := []struct{ solver, budget string }{{"go", "65536"}, {"self", "65536"}, {"go", "1"}, {"self", "1"}}
	for batch := 0; batch < batches; batch++ {
		batchSeed := seed + int64(batch)
		laws := scalarOracleBatch(batchSeed)
		var source strings.Builder
		byName := map[string]scalarOracleLaw{}
		for _, law := range laws {
			source.WriteString(law.code)
			byName[law.name] = law
		}
		source.WriteString("main: (): i32 = 0\n")
		path := filepath.Join(t.TempDir(), "scalar.oak")
		if err := os.WriteFile(path, []byte(source.String()), 0600); err != nil {
			t.Fatal(err)
		}
		for _, mode := range modes {
			start := time.Now()
			code, out := oak(t, "prove", "--solver", mode.solver, "--cases", mode.budget, "--cross", "none", path)
			if code > 1 {
				t.Fatalf("seed %d, %v, exit %d:\n%s\n%s", batchSeed, mode, code, out, source.String())
			}
			seen := map[string]bool{}
			counts := map[string]int{}
			for _, row := range scalarProofRow.FindAllStringSubmatch(out, -1) {
				status, name, detail := row[1], row[2], row[3]
				law, ok := byName[name]
				if !ok || seen[name] {
					t.Fatalf("seed %d: unexpected row %s", batchSeed, row[0])
				}
				counts[status]++
				seen[name] = true
				if status == "decided" && law.falseCases != 0 || status == "refuted" && law.falseCases == 0 {
					t.Fatalf("seed %d, %v: %s, %d false assignments; first %v\n%s", batchSeed, mode, row[0], law.falseCases, law.first, law.code)
				}
				if status == "refuted" {
					x, y := 0, 0
					for _, a := range scalarAssignment.FindAllStringSubmatch(detail, -1) {
						n, err := strconv.Atoi(a[2])
						if err != nil {
							t.Fatal(err)
						}
						if a[1] == "x" {
							x = n
						} else {
							y = n
						}
					}
					if law.holds(x&law.typ.mask(), y&law.typ.mask()) {
						t.Fatalf("seed %d, %v: reported assignment satisfies the law: %s\n%s", batchSeed, mode, row[0], law.code)
					}
				}
				if mode.solver == "go" && mode.budget == "65536" && status == "open" {
					t.Fatalf("finite Go coverage: seed %d: %s", batchSeed, row[0])
				}
			}
			if len(seen) != len(laws) {
				t.Fatalf("seed %d, %v: got %d of %d rows:\n%s", batchSeed, mode, len(seen), len(laws), out)
			}
			if counts["decided"] == 0 || counts["refuted"] == 0 || mode.budget == "1" && counts["open"] == 0 {
				t.Fatalf("seed %d, %v: coverage %v", batchSeed, mode, counts)
			}
			t.Logf("seed=%d solver=%s budget=%s decided=%d refuted=%d open=%d elapsed=%s", batchSeed, mode.solver, mode.budget, counts["decided"], counts["refuted"], counts["open"], time.Since(start).Round(time.Millisecond))
		}
	}
}
