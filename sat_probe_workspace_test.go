package main

import (
	"bytes"
	"encoding/binary"
	"os"
	"slices"
	"testing"

	"github.com/SCKelemen/oak/prove"
)

// Two solutions in one physical arena, separated by a rejected header and a
// pending conflict. The second rebuild begins with deliberately stale words.
func TestOakSATProbingReusedWorkspace(t *testing.T) {
	driver, err := os.ReadFile("prove/testdata/probe_workspace_driver.oak")
	if err != nil {
		t.Fatal(err)
	}
	// The complete production solver is used, including probing and both CSR rebuilds.
	sources := "package main\n" +
		lratSourceRegion(t, oakLRATSource, "LRAT_MAGIC: u32", "LRAT_ACCEPTED: u32") +
		oakSATSource + "\n" + string(driver)
	solver := lratEntryBinary(t, sources)
	variables, clauses := bothPolarityProbeFormula()
	cnf := cnfOf(variables, clauses)
	frame, err := prove.EncodeLRATWords(cnf.Text, "")
	if err != nil {
		t.Fatal(err)
	}
	var input bytes.Buffer
	if err := binary.Write(&input, binary.LittleEndian, append([]uint32{uint32(len(frame))}, frame...)); err != nil {
		t.Fatal(err)
	}
	out := []byte(lratEntryRun(t, solver, input.Bytes()))
	if len(out) < 4 {
		t.Fatal("missing proof record length")
	}
	n := int(binary.LittleEndian.Uint32(out))
	if n == 0 || len(out) != 2*(4+4*n) || !slices.Equal(out[:4+4*n], out[4+4*n:]) {
		t.Fatal("a different proof record was produced after arena reuse")
	}
	proof := make([]uint32, n)
	if err := binary.Read(bytes.NewReader(out[4:4+4*n]), binary.LittleEndian, proof); err != nil {
		t.Fatal(err)
	}
	if _, err := prove.CheckLRATWordsAgainst(cnf.Text, proof); err != nil {
		t.Fatal(err)
	}
}
