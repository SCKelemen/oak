package asm

import (
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestModelDifferentialDump writes the model differential's generated
// bodies, each with the interpreter's outcome on its input rows, as law
// files for the prover (OAK_MODEL_DIFF_DUMP=<dir>; skipped when unset).
// The prover's own lowerings never meet this test's model: the shell
// written in Oak parses, types and lowers each body itself, so the bodies
// that caught the model's three classes are run through it too
// (TestOakShellAgreesWithTheInterpreterOnModelBodies in the root package,
// over the same directory).
//
// Every row is a theorem with no parameters, named by what it must be:
//
//   - k<body>_<row>_t: the body's value there, which no lane may refute;
//   - k<body>_<row>_f: the false twin (the value's low bit flipped, or the
//     Bool negated), which no lane may decide;
//   - k<body>_<row>_trap: a row where the interpreter traps, which no lane
//     may decide.
//
// A float result is read through its bits, and a NaN through is_nan: which
// NaN an operation yields is the implementation's (docs/spec/20-types.md
// section 11.3.3). The rows are mdRows', with its exclusions (no signaling
// NaN where min_num or max_num reads one, no NaN where a widening's sign
// or payload is read). OAK_MODEL_DIFF_DUMP_BODIES sets the number of
// random bodies after the systematic ones (default 3000),
// OAK_MODEL_DIFF_SEED the seed and OAK_MODEL_DIFF_DEPTH the depth bound,
// as for TestModelDifferential.
func TestModelDifferentialDump(t *testing.T) {
	dir := os.Getenv("OAK_MODEL_DIFF_DUMP")
	if dir == "" {
		t.Skip("OAK_MODEL_DIFF_DUMP is not set")
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	randomBodies := mdEnvInt("OAK_MODEL_DIFF_DUMP_BODIES", 3000)
	seed := int64(mdEnvInt("OAK_MODEL_DIFF_SEED", mdSeed))
	depth := mdEnvInt("OAK_MODEL_DIFF_DEPTH", 4)
	const perFile = 150

	var file strings.Builder
	files, bodies, rows, traps, skipped := 0, 0, 0, 0, 0
	flush := func() {
		if file.Len() == 0 {
			return
		}
		file.WriteString("\nmain: (): i32 = 0\n")
		path := filepath.Join(dir, fmt.Sprintf("bodies_%04d.oak", files))
		if err := os.WriteFile(path, []byte(file.String()), 0o644); err != nil {
			t.Fatal(err)
		}
		files++
		file.Reset()
	}
	emit := func(b *mdBody, inputs [][]uint64) {
		compiled, reject := mdCompile(b)
		if compiled == nil || reject != "" {
			return
		}
		// Not f<N>: f16, f32 and f64 name primitive types, and a function
		// may not take a type's name (OAK-T1003).
		name := fmt.Sprintf("body%d", bodies)
		var theorems strings.Builder
		for r, row := range inputs {
			result, err := compiled.interpret(row)
			if err != nil {
				skipped++
				continue
			}
			args := make([]string, len(row))
			for i, p := range b.params {
				args[i] = mdArgument(p.typ, row[i])
			}
			call := name + "(" + strings.Join(args, ", ") + ")"
			stem := fmt.Sprintf("k%d_%d", bodies, r)
			if result.trapped {
				fmt.Fprintf(&theorems, "%s_trap: theorem () { %s }\n", stem, mdClaim(b.result, call, 0))
				traps++
				continue
			}
			value := result.value
			if mdIsFloat(b.result) && isNaNBits(value, mdBits(b.result)) {
				fmt.Fprintf(&theorems, "%s_t: theorem () { is_nan(%s) }\n%s_f: theorem () { !is_nan(%s) }\n", stem, call, stem, call)
			} else {
				fmt.Fprintf(&theorems, "%s_t: theorem () { %s }\n%s_f: theorem () { %s }\n", stem, mdClaim(b.result, call, value), stem, mdClaim(b.result, call, value^1))
			}
			rows++
		}
		if theorems.Len() == 0 {
			return
		}
		fmt.Fprintf(&file, "// %s\n%s%s\n", b.family, strings.Replace(b.source(), "f:", name+":", 1), theorems.String())
		bodies++
		if bodies%perFile == 0 {
			flush()
		}
	}
	rng := rand.New(rand.NewSource(seed))
	mdSystematic(func(b *mdBody) { emit(b, mdRows(rng, b, 160, 16)) })
	for range randomBodies {
		b := mdRandomBody(rng, depth)
		emit(b, mdRows(rng, b, 0, 24))
	}
	flush()
	t.Logf("seed %d: %d bodies, %d rows, %d trap rows, in %d files under %s; %d rows the harness could not evaluate", seed, bodies, rows, traps, files, dir, skipped)
}

// mdClaim is the claim that the call's result has the given bits: a float
// through its bits, a Bool as itself or its negation.
func mdClaim(typ, call string, bits uint64) string {
	w := mdBits(typ)
	switch {
	case typ == "Bool":
		if bits&1 == 1 {
			return call
		}
		return "!" + call
	case mdIsFloat(typ):
		return fmt.Sprintf("u%d_bits_%s(%s) == u%d(%d)", w, typ, call, w, bits&mask(w))
	}
	return fmt.Sprintf("%s == %s", call, mdArgument(typ, bits))
}
