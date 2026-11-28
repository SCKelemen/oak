package main

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	_ "embed"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
	oaktarget "github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// The bit-level solver written in Oak (docs/spec/125-verification.md
// section 7): the twin of asm/blast.go the prover runs beside it under
// `oak prove --solver oak`.
//
//go:embed prove/solver/bdd.oak
var oakSolverSource string

// The theorem lowering written in Oak (asm/syntax.go serializes for it).
//
//go:embed prove/solver/lower.oak
var oakLoweringSource string

// oakSyntaxSource is the syntax serializer written in Oak
// (prove/solver/syntax.oak): the raw parse tree (asm/rawsyntax.go) to the
// syntax table the lowering reads.
//
//go:embed prove/solver/syntax.oak
var oakSyntaxSource string

// oakTreeSource is the lexer and parser written in Oak
// (prove/solver/tree.oak): a law file's bytes to the raw parse tree the
// serializer reads.
//
//go:embed prove/solver/tree.oak
var oakTreeSource string

// oakProtocolSource is the protocol lowering written in Oak
// (prove/solver/protocol.oak): a protocol declaration to the state and
// step types and the projected functions, as compiler/protocols.go builds.
//
//go:embed prove/solver/protocol.oak
var oakProtocolSource string

// oakShellSource is the prover's shell written in Oak
// (prove/solver/shell.oak): `oak prove` on a law file, file to rows.
//
//go:embed prove/solver/shell.oak
var oakShellSource string

// oakLeanSource is the Lean projection written in Oak
// (prove/solver/lean.oak): the theorems and what they reach, rendered to
// the text codegen/lean writes.
//
//go:embed prove/solver/lean.oak
var oakLeanSource string

// oakExploreSource is the protocol invariant and liveness exploration
// written in Oak (prove/solver/explore.oak).
//
//go:embed prove/solver/explore.oak
var oakExploreSource string

// oakWitnessSource is the compiled-program witness written in Oak
// (prove/solver/witness.oak).
//
//go:embed prove/solver/witness.oak
var oakWitnessSource string

// oakDriverHelpersSource holds the driver's shared helpers
// (prove/solver/driver.oak): externs, reports, stream reading, and the
// buffer-owning entry points around the Oak lowering.
//
//go:embed prove/solver/driver.oak
var oakDriverHelpersSource string

// The LRAT certificate checker (prove/solver/lrat.oak): the twin of
// internal/lrat/lrat.go for the certificate rung, reached through
// OAK_SOLVER_MODE=lrat with the encoded formula and certificate on stdin.
//
//go:embed prove/solver/lrat.oak
var oakLRATSource string

// Verified scalar guards; foreign targets retain the Oak definitions.
//
//go:embed prove/solver/lrat.arm64.oakasm
var oakLRATArm64Source string

//go:embed prove/solver/lrat.rv64.oakasm
var oakLRATRV64Source string

// The SAT solver written in Oak (prove/solver/sat.oak): conflict-driven
// clause learning emitting LRAT, reached through OAK_SOLVER_MODE=sat with
// the encoded formula on stdin; the default solver of the certificate rung.
//
//go:embed prove/solver/sat.oak
var oakSATSource string

// Independent admission of a SAT model against the original formula.
//
//go:embed prove/solver/model.oak
var oakModelSource string

// The clause engine written in Oak (prove/solver/cnf.oak): the diagram
// engine's term walk emitting Tseitin clauses, reached through
// OAK_SOLVER_MODE=cnf with the problem table on stdin.
//
//go:embed prove/solver/cnf.oak
var oakCNFSource string

// The certificate rung inside the prover written in Oak
// (prove/solver/certify.oak): clauses, solver, and checker in one process
// for `--solver self`.
//
//go:embed prove/solver/certify.oak
var oakCertifySource string

// oakSolverDriverSource is the driver around the solver: it reads its
// order slot from OAK_SOLVER_VARIANT and the problems from its standard
// input (a header of count, largest term count, budget, and word total,
// then per theorem the variant count and per variant the word count and
// the words), solves each theorem's problem in its slot,
// and prints `index status nodes count vars...`, the vars those set on a
// failing path when the theorem is refuted. The program is the same for
// every run, so its binary is built once and kept.
const oakSolverDriverSource = `package main

import("host")

// lower_and_solve lowers the serialized syntax table (n_syn words of
// whole) under the slot's order and decides: the exhaustive rung when
// the domain fits the cases bound and the body has no loop (slot 0 alone;
// the other orders stand aside), else a witnessed refutation, the
// diagram's verdict, or the reason the lowering declined.
lower_and_solve: (l: Layout, lw: Lower, ser: Ser, ser_raw: c.Ptr, table_raw: c.Ptr, work_raw: c.Ptr, built_raw: c.Ptr, whole: []u32, n_syn: u32, budget: u32, slot: u32, index: u32, cases: u32): () {
  sx: []u32 = subslice(whole, u32(0), n_syn)
  dump_syntax(sx, index)
  witness: [512]u32
  none: [1]u32
  dom: [256]u64
  total: u64 = theorem_domain(sx, u64(cases), span(&dom))
  exhaustive: Bool = total != DOMAIN_INFINITE && !has_loop(sx)
  exhaustive ? {
    slot != u32(0) ? { report(index, STATUS_EXCEEDED, REASON_ORDER, u32(1), view(&none), u32(0)) } | {
      n: u32 = lower_in_oak(lw, work_raw, built_raw, sx, budget, slot, span(&witness), false)
      n < u32(0x80000000) ? {
        verdict: u32 = enumerate_in_oak(lw, work_raw, built_raw, sx, span(&dom), total, span(&witness))
        verdict == u32(7) ? {
          listed: u32 = witness[u32(0)]
          bits: []u32 = view(&witness)
          report_lowered(index, u32(7), u32(0), u32(1), subslice(bits, u32(1), listed), listed, ser, ser_raw)
        } | { report(index, verdict, u32_trunc_u64(total), u32(1), view(&none), u32(0)) }
      } | {
        reason: u32 = NONE - n
        report(index, STATUS_UNSUPPORTED, reason, u32(1), view(&none), u32(0))
      }
    }
  } | {
  n: u32 = lower_in_oak(lw, work_raw, built_raw, sx, budget, slot, span(&witness), true)
  n == WITNESSED ? {
    // A witness input refuted the theorem (or fired a trap): reported
    // with the input's set leaf bits, no diagram built.
    verdict: u32 = witness[u32(0)] / u32(65536)
    listed: u32 = witness[u32(0)] % u32(65536)
    bits: []u32 = view(&witness)
    report_lowered(index, verdict, u32(0), u32(1), subslice(bits, u32(1), listed), listed, ser, ser_raw)
  } | {
    n < u32(0x80000000) ? { solve_lowered(l, lw, work_raw, table_raw, built_raw, n, index, ser, ser_raw) } | {
      reason: u32 = NONE - n
      report(index, reason == REASON_ORDER ? { STATUS_EXCEEDED } | { STATUS_UNSUPPORTED }, reason, u32(1), view(&none), u32(0))
    }
  } }
}

lower_serialized: (l: Layout, lw: Lower, ser: Ser, ser_raw: c.Ptr, table_raw: c.Ptr, work_raw: c.Ptr, built_raw: c.Ptr, out_raw: c.Ptr, n_syn: u32, budget: u32, slot: u32, index: u32, cases: u32): () {
  unsafe {
    obuf: Buffer[u32] = c.own[u32](out_raw, ser.out_total)
    lower_and_solve(l, lw, ser, ser_raw, table_raw, work_raw, built_raw, view(&obuf), n_syn, budget, slot, index, cases)
    released_o: c.Ptr = c.disown(obuf)
  }
}

// parse_files parses every source file of the stream (its leading files
// section: the count, then per file the byte count and the bytes, four per
// word) into the arena: word 0 the file count, then per file the table's
// offset, word count (0 when the file did not parse), and parse reason.
// Returns the stream offset where the theorems begin.
parse_files: (par: Par, par_raw: c.Ptr, data: []u32, arena: [*]u32): u32 {
  nfiles: u32 = data[u32(1)]
  arena[u32(0)] = nfiles
  off: u32 = 2
  at: u32 = u32(1) + nfiles * u32(3)
  f: u32 = 0
  unsafe {
    pbuf: Buffer[u32] = c.own[u32](par_raw, par.total)
    while f < nfiles {
      nbytes: u32 = data[off]
      off = off + u32(1)
      nwords: u32 = (nbytes + u32(3)) / u32(4)
      src: []u32 = subslice(data, off, nwords)
      cap: u32 = nbytes * u32(16) + u32(16384)
      n: u32 = parse_source(par, span(&pbuf), src, nbytes, arena, at, cap)
      arena[u32(1) + f * u32(3)] = at
      arena[u32(2) + f * u32(3)] = n
      arena[u32(3) + f * u32(3)] = parse_reason(par, span(&pbuf))
      at = at + cap
      off = off + nwords
      f = f + u32(1)
    }
    released_p: c.Ptr = c.disown(pbuf)
  }
  off
}

// files_arena_words: the arena the files section needs.
files_arena_words: (data: []u32): u32 {
  nfiles: u32 = data[u32(1)]
  total: u32 = u32(1) + nfiles * u32(3)
  off: u32 = 2
  f: u32 = 0
  while f < nfiles {
    nbytes: u32 = data[off]
    total = total + nbytes * u32(16) + u32(16384)
    off = off + u32(1) + (nbytes + u32(3)) / u32(4)
    f = f + u32(1)
  }
  total
}

// find_theorem finds the named theorem (its bytes in name, n of them) in
// the parsed files: the file's table offset and length and the function
// index, through out (3 words; word 3 the first parse failure's reason);
// false when no file declares it.
find_theorem: (arena: []u32, name: []u32, n: u32, out: [*]u32): Bool {
  nfiles: u32 = arena[u32(0)]
  found: Bool = false
  out[u32(3)] = u32(0)
  f: u32 = 0
  while f < nfiles && !found {
    at: u32 = arena[u32(1) + f * u32(3)]
    len_f: u32 = arena[u32(2) + f * u32(3)]
    (len_f == u32(0) && out[u32(3)] == u32(0)) ? { out[u32(3)] = arena[u32(3) + f * u32(3)] } | { }
    len_f > u32(0) ? {
      rx: []u32 = subslice(arena, at, len_f)
      fi: u32 = raw_find_function_named(rx, name, n)
      fi != NONE ? {
        out[u32(0)] = at
        out[u32(1)] = len_f
        out[u32(2)] = fi
        found = true
      } | { }
    } | { }
    f = f + u32(1)
  }
  found
}

// shell_mode: OAK_SOLVER_MODE=prove selects the prover's shell (shell.oak).
shell_mode: (): Bool {
  p: c.Ptr = c_getenv(c.cstr("OAK_SOLVER_MODE\0"))
  is_prove: Bool = false
  unsafe {
    value: []u8 = c.borrow_string(p)
    is_prove = len(value) == u32(5) && value[u32(0)] == u8(112) && value[u32(1)] == u8(114)
  }
  is_prove
}

// lrat_mode: OAK_SOLVER_MODE=lrat selects the certificate checker (lrat.oak).
lrat_mode: (): Bool {
  p: c.Ptr = c_getenv(c.cstr("OAK_SOLVER_MODE\0"))
  is_lrat: Bool = false
  unsafe {
    value: []u8 = c.borrow_string(p)
    is_lrat = len(value) == u32(4) && value[u32(0)] == u8(108) && value[u32(1)] == u8(114)
  }
  is_lrat
}

main: (): i32 {
  code: i32 = shell_mode() ? { shell_main() } | { lrat_mode() ? { lrat_main() } | { sat_mode() ? { sat_main() } | { cnf_mode() ? { cnf_main() } | { stream_main() } } } }
  write_flush()
  code
}

// lrat_fill copies n words from src into dst.
lrat_fill: (dst: [*]u32, src: []u32, n: u32): () {
  i: u32 = 0
  while i < n && i < len(src) && i < len(dst) {
    dst[i] = src[i]
    i = i + u32(1)
  }
}

// lrat_words_at assembles little-endian words from bytes into words[at..].
lrat_words_at: (bytes: []u8, words: [*]u32, at: u32, count: u32): () {
  i: u32 = 0
  while i < count {
    words[at + i] = u32(bytes[i * u32(4)]) | (u32(bytes[i * u32(4) + u32(1)]) << u32(8)) | (u32(bytes[i * u32(4) + u32(2)]) << u32(16)) | (u32(bytes[i * u32(4) + u32(3)]) << u32(24))
    i = i + u32(1)
  }
}

// lrat_main reads the encoded formula and certificate (lrat.oak's word
// protocol) from standard input, checks it over caller-owned storage sized
// from the header, and writes one line: lrat status additions deletions.
// sat_mode: OAK_SOLVER_MODE=sat selects the SAT solver (sat.oak).
sat_mode: (): Bool {
  p: c.Ptr = c_getenv(c.cstr("OAK_SOLVER_MODE\0"))
  is_sat: Bool = false
  unsafe {
    value: []u8 = c.borrow_string(p)
    is_sat = len(value) == u32(3) && value[u32(0)] == u8(115) && value[u32(1)] == u8(97)
  }
  is_sat
}

// sat_main reads the encoded formula (lrat.oak's word protocol with no
// steps; header word 5 the clause capacity, 6 the literal store capacity,
// 7 the conflict budget), solves it, and writes the certificate lines as
// they are learned, then the verdict line and, when satisfiable, the model.
sat_main: (): i32 {
  chunk_raw: c.Ptr = malloc(c.Size(CHUNK))
  chunk_raw == c.null() ? { sat_report_unknown(SAT_EXCEEDED_STORE, u32(0)) } | {
    header_bytes: [32]u8
    h: [8]u32
    read_fully(chunk_raw, span(&header_bytes), u32(32)) ? {
      words_of(view(&header_bytes), span(&h), LRAT_HEADER_WORDS)
      sat_read_formula(chunk_raw, view(&h))
    } | { sat_report_unknown(SAT_MALFORMED, u32(0)) }
    free(chunk_raw)
  }
  0
}

sat_read_formula: (chunk_raw: c.Ptr, h: []u32): () {
  n: u32 = h[u32(3)]
  h[u32(0)] == LRAT_MAGIC && h[u32(4)] == u32(0) && h[u32(2)] <= n ? {
    // Leave room for the header and the extra slot in each arena capacity.
    fits: Bool = n <= u32(1073741823) - LRAT_HEADER_WORDS &&
      h[u32(5)] < SAT_NONE && h[u32(6)] < SAT_NONE &&
      sat_allocation_fits(h[u32(1)], h[u32(5)] + u32(1), h[u32(6)] + u32(1), u32(0))
    fits ? {
      total: u32 = LRAT_HEADER_WORDS + n
      raw: c.Ptr = malloc(c.Size(total * u32(4)))
      raw != c.null() ? {
        unsafe {
          words: Buffer[u32] = c.own[u32](raw, total)
          lrat_fill(span(&words), h, LRAT_HEADER_WORDS)
          read_final_words(chunk_raw, span(&words), LRAT_HEADER_WORDS) ? {
            sat_run_formula(view(&words))
          } | { sat_report_unknown(SAT_MALFORMED, u32(0)) }
          free(c.disown(words))
        }
      } | { sat_report_unknown(SAT_EXCEEDED_STORE, u32(0)) }
    } | { sat_report_unknown(SAT_EXCEEDED_STORE, u32(0)) }
  } | { sat_report_unknown(SAT_MALFORMED, u32(0)) }
}

// Decode the remaining words in bounded chunks, then require exact EOF.
read_final_words: (chunk_raw: c.Ptr, words: [*]u32, start: u32): Bool {
  block: [4096]u8
  at: u32 = start
  ok: Bool = at <= len(words)
  while ok && at < len(words) {
    count: u32 = len(words) - at
    count > u32(1024) ? { count = u32(1024) }
    ok = read_fully(chunk_raw, span(&block), count * u32(4))
    ok ? { lrat_words_at(view(&block), words, at, count) }
    at = at + count
  }
  ok && u64(c_read(c.Int(0), chunk_raw, c.Size(1))) == u64(0)
}

// The standalone reader has checked both capacity increments and the arena footprint.
sat_run_formula: (words: []u32): () {
  variables: u32 = words[u32(1)]
  l: SatLayout = sat_layout(variables, words[u32(5)] + u32(1), words[u32(6)] + u32(1), u32(0))
  raw: c.Ptr = malloc(c.Size(l.total * u32(4)))
  raw != c.null() ? {
    unsafe {
      arena: Buffer[u32] = c.own[u32](raw, l.total)
      status: u32 = SAT_MALFORMED
      sat_init(l, span(&arena), words, words[u32(7)], false) ? {
        status = sat_solve(l, span(&arena))
      } | { status = sat_state(l, span(&arena), ST_STATUS) }
      status == SAT_SATISFIABLE ? {
        arena_view: []u32 = view(&arena)
        assignment: []u32 = subslice(arena_view, l.assign_at, variables)
        sat_check_model(words, assignment) ? { } | { status = SAT_MALFORMED }
      }
      sat_report(l, span(&arena), status, variables)
      free(c.disown(arena))
    }
  } | { sat_report_unknown(SAT_EXCEEDED_STORE, u32(0)) }
}

// sat_report writes the verdict line and, when satisfiable, the model.
sat_report: (l: SatLayout, arena: [*]u32, status: u32, variables: u32): () {
  // A comment line with the run's counts: conflicts, probed variables,
  // units from probing, eliminated variables, subsumed clauses,
  // strengthened clauses.
  write_byte(u8(99))
  write_byte(u8(32))
  write_u32(sat_state(l, arena, ST_CONFLICTS))
  write_byte(u8(32))
  write_u32(sat_state(l, arena, ST_PROBED))
  write_byte(u8(32))
  write_u32(sat_state(l, arena, ST_PROBE_UNITS))
  write_byte(u8(32))
  write_u32(sat_state(l, arena, ST_ELIMINATED))
  write_byte(u8(32))
  write_u32(sat_state(l, arena, ST_SUBSUMED))
  write_byte(u8(32))
  write_u32(sat_state(l, arena, ST_STRENGTHENED))
  // Appended diagnostic fields: decisions, watch visits, blocker hits.
  write_byte(u8(32))
  write_u32(sat_state(l, arena, ST_DECISIONS))
  write_byte(u8(32))
  write_u32(sat_state(l, arena, ST_WATCH_VISITS))
  write_byte(u8(32))
  write_u32(sat_state(l, arena, ST_BLOCK_HITS))
  write_byte(u8(10))
  status == SAT_SATISFIABLE ? {
    write_byte(u8(115))
    write_byte(u8(32))
    write_byte(u8(83))
    write_byte(u8(65))
    write_byte(u8(84))
    write_byte(u8(73))
    write_byte(u8(83))
    write_byte(u8(70))
    write_byte(u8(73))
    write_byte(u8(65))
    write_byte(u8(66))
    write_byte(u8(76))
    write_byte(u8(69))
    write_byte(u8(10))
    write_byte(u8(118))
    v: u32 = 0
    while v < variables {
      write_byte(u8(32))
      arena[l.assign_at + v] == u32(2) ? { } | { write_byte(u8(45)) }
      write_u32(v + u32(1))
      v = v + u32(1)
    }
    write_byte(u8(32))
    write_byte(u8(48))
    write_byte(u8(10))
  } | {
    status == SAT_UNSATISFIABLE ? {
      write_byte(u8(115))
      write_byte(u8(32))
      write_byte(u8(85))
      write_byte(u8(78))
      write_byte(u8(83))
      write_byte(u8(65))
      write_byte(u8(84))
      write_byte(u8(73))
      write_byte(u8(83))
      write_byte(u8(70))
      write_byte(u8(73))
      write_byte(u8(65))
      write_byte(u8(66))
      write_byte(u8(76))
      write_byte(u8(69))
      write_byte(u8(10))
    } | {
      sat_report_unknown(status, sat_state(l, arena, ST_CONFLICTS))
    }
  }
}

sat_report_unknown: (status: u32, conflicts: u32): () {
  prefix: [10]u8 = [10]u8{115, 32, 85, 78, 75, 78, 79, 87, 78, 32} // "s UNKNOWN "
  write_span(view(&prefix), u32(0), u32(10))
  write_u32(status)
  write_byte(u8(32))
  write_u32(conflicts)
  write_byte(u8(10))
}

// cnf_mode: OAK_SOLVER_MODE=cnf selects the clause engine (cnf.oak) with
// the SAT solver behind it: the problem table in, the formula, the
// certificate, and the verdict out.
cnf_mode: (): Bool {
  p: c.Ptr = c_getenv(c.cstr("OAK_SOLVER_MODE\0"))
  is_cnf: Bool = false
  unsafe {
    value: []u8 = c.borrow_string(p)
    is_cnf = len(value) == u32(3) && value[u32(0)] == u8(99) && value[u32(1)] == u8(110)
  }
  is_cnf
}

// cnf_main reads a four-word header { problem words, node budget, clause
// region words, conflict budget } and the problem table, lowers the terms
// to clauses in Oak, prints the formula (p, f, and i lines), and solves it.
// For UNSAT it checks the recorded proof in Oak and writes the record if
// requested. A constant obligation prints "s CONSTANT 1" (proven) or
// "s CONSTANT 2" (refuted). Admission and lowering failures print "s UNKNOWN 7".
cnf_main: (): i32 {
  chunk: c.Ptr = malloc(c.Size(CHUNK))
  reported: Bool = false
  chunk != c.null() ? {
    // The four driver words and the eight problem header words are fixed.
    bytes: [48]u8
    header: [12]u32
    read_fully(chunk, span(&bytes), u32(48)) ? {
      words_of(view(&bytes), span(&header), u32(12))
      combined: []u32 = view(&header)
      inner: []u32 = subslice(combined, u32(4), HEADER_WORDS)
      reported = cnf_read_problem(chunk, header[0], header[1], header[2], header[3], inner)
    }
    free(chunk)
  }
  !reported ? {
    line: [12]u8 = [12]u8{115, 32, 85, 78, 75, 78, 79, 87, 78, 32, 55, 10} // "s UNKNOWN 7"
    write_span(view(&line), u32(0), len(view(&line)))
  }
  0
}

cnf_read_problem: (chunk: c.Ptr, words: u32, cap: u32, clause_words: u32, conflicts: u32, header: []u32): Bool {
  terms: u32 = problem_terms(header)
  size: u64 = u64(HEADER_WORDS) + u64(problem_leaves(header)) * u64(LEAF_WORDS) +
    u64(terms) * u64(TERM_WORDS) + u64(problem_roots(header)) + u64(problem_select_slots(header)) * u64(64)
  reported: Bool = false
  size == u64(words) && words <= u32(1073741823) && terms > u32(0) && problem_roots(header) > u32(0) &&
    cap <= u32(1073741824) && clause_words >= LRAT_HEADER_WORDS ? {
    // A single-variant BDD arena has the complete base layout. The dedicated
    // CNF protocol supplies its clause region independently of the term count.
    total: u64 = bdd_allocation_words(cap, terms + u32(1), next_pow2(cap * u32(2)), u32(1)) + u64(clause_words)
    total <= u64(1073741823) ? {
      raw: c.Ptr = malloc(c.Size(words * u32(4)))
      raw != c.null() ? {
        unsafe {
          problem: Buffer[u32] = c.own[u32](raw, words)
          lrat_fill(span(&problem), header, HEADER_WORDS)
          read_final_words(chunk, span(&problem), HEADER_WORDS) ? {
            l: Layout = layout_for_clauses(cap, terms + u32(1), clause_words)
            reported = cnf_run_problem(l, view(&problem), conflicts)
          }
          free(c.disown(problem))
        }
      }
    }
  }
  reported
}

cnf_run_problem: (l: Layout, problem: []u32, conflicts: u32): Bool {
  raw: c.Ptr = malloc(c.Size(l.total * u32(4)))
  reported: Bool = false
  raw != c.null() ? {
    unsafe {
      arena: Buffer[u32] = c.own[u32](raw, l.total)
      outcome: u32 = cnf_lower(l, span(&arena), problem)
      outcome == CNF_PROVEN || outcome == CNF_REFUTED ? {
        prefix: [11]u8 = [11]u8{115, 32, 67, 79, 78, 83, 84, 65, 78, 84, 32} // "s CONSTANT "
        write_span(view(&prefix), u32(0), len(view(&prefix)))
        write_u32(outcome)
        write_byte(u8(10))
        reported = true
      } | {
        outcome == CNF_CLAUSE && cnf_sat_capacity_fits(span(&arena), l.clauses_at) ? {
          cnf_write_formula(l, span(&arena))
          cnf_set_capacities(span(&arena), l.clauses_at, conflicts)
          region: []u32 = view(&arena)
          words: u32 = LRAT_HEADER_WORDS + region[l.clauses_at + u32(3)]
          reported = cnf_solve_formula(subslice(region, l.clauses_at, words), conflicts)
        }
      }
      free(c.disown(arena))
    }
  }
  reported
}

cnf_solve_formula: (formula: []u32, conflict_budget: u32): Bool {
  variables: u32 = formula[u32(1)]
  clause_cap: u32 = formula[u32(5)]
  store_cap: u32 = formula[u32(6)]
  record_cap: u32 = sat_record_cap(sat_conflicts(conflict_budget, formula[u32(2)]), len(formula))
  reported: Bool = false
  sat_allocation_fits(variables, clause_cap, store_cap, record_cap) ? {
    sl: SatLayout = sat_layout(variables, clause_cap, store_cap, record_cap)
    sat_raw: c.Ptr = malloc(c.Size(sl.total * u32(4)))
    sat_raw != c.null() ? {
      unsafe {
        sat_arena: Buffer[u32] = c.own[u32](sat_raw, sl.total)
        status: u32 = SAT_MALFORMED
        sat_init(sl, span(&sat_arena), formula, conflict_budget, true) ? {
          status = sat_solve(sl, span(&sat_arena))
        } | { status = sat_state(sl, span(&sat_arena), ST_STATUS) }
        status == SAT_UNSATISFIABLE ? {
          length: u32 = sat_record_finish(sl, span(&sat_arena))
          checked: [3]u32
          checked[u32(0)] = LRAT_CAPACITY
          checked[u32(1)] = u32(0)
          checked[u32(2)] = u32(0)
          length > u32(0) ? {
            sat_view: []u32 = view(&sat_arena)
            record: []u32 = subslice(sat_view, sl.record_at, length)
            accepted: u32 = lrat_check_record(formula, record, span(&checked))
            checked[u32(0)] = accepted
            path_buf: [1024]u8
            path_env: c.Ptr = c_getenv(c.cstr("OAK_RECORD_FILE\0"))
            requested: []u8 = c.borrow_string(path_env)
            len(requested) > u32(0) ? {
              path_len: u32 = copy_env(path_env, span(&path_buf))
              path_len > u32(0) ? {
                path_view: []u8 = view(&path_buf)
                path: []u8 = subslice(path_view, u32(0), path_len + u32(1))
                write_words_file(path, record) ? { } | { checked[u32(0)] = LRAT_CAPACITY }
              } | { checked[u32(0)] = LRAT_CAPACITY }
            }
          } | { }
          write_byte(u8(108))
          write_byte(u8(114))
          write_byte(u8(97))
          write_byte(u8(116))
          write_byte(u8(32))
          write_u32(checked[u32(0)])
          write_byte(u8(32))
          write_u32(checked[u32(1)])
          write_byte(u8(32))
          write_u32(checked[u32(2)])
          write_byte(u8(10))
          checked[u32(0)] == LRAT_ACCEPTED ? { } | {
            status = checked[u32(0)] == LRAT_CAPACITY ? { SAT_EXCEEDED_STORE } | { SAT_MALFORMED }
          }
        } | { }
        status == SAT_SATISFIABLE ? {
          sat_view: []u32 = view(&sat_arena)
          assignment: []u32 = subslice(sat_view, sl.assign_at, variables)
          sat_check_model(formula, assignment) ? { } | { status = SAT_MALFORMED }
        } | { }
        sat_report(sl, span(&sat_arena), status, variables)
        free(c.disown(sat_arena))
        reported = true
      }
    }
  }
  reported
}

lrat_main: (): i32 {
  status: u32 = LRAT_CAPACITY
  out: [3]u32 = [3]u32{7, 0, 0}
  chunk_raw: c.Ptr = malloc(c.Size(CHUNK))
  chunk_raw != c.null() ? {
    header_bytes: [32]u8
    h: [8]u32
    header_ok: Bool = read_fully(chunk_raw, span(&header_bytes), u32(32))
    header_ok ? {
      words_of(view(&header_bytes), span(&h), LRAT_HEADER_WORDS)
      h[u32(0)] == LRAT_MAGIC ? {
      lrat_header_fits(view(&h)) ? {
        body_words: u32 = h[u32(3)] + h[u32(4)]
        total: u32 = LRAT_HEADER_WORDS + body_words
        // The header guard bounds total * 4, and total is at least eight.
        bytes_raw: c.Ptr = malloc(c.Size(total * u32(4)))
        words_raw: c.Ptr = malloc(c.Size(total * u32(4)))
        unsafe {
          bytes_raw != c.null() && words_raw != c.null() ? {
            body: Buffer[u8] = c.own[u8](bytes_raw, total * u32(4))
            words: Buffer[u32] = c.own[u32](words_raw, total)
            body_ok: Bool = read_fully(chunk_raw, span(&body), body_words * u32(4))
            // A raw stream is exactly one record, including byte framing.
            body_ok = body_ok && u64(c_read(c.Int(0), chunk_raw, c.Size(1))) == u64(0)
            body_ok ? {
              lrat_fill(span(&words), view(&h), LRAT_HEADER_WORDS)
              lrat_words_at(view(&body), span(&words), LRAT_HEADER_WORDS, body_words)
              status = lrat_check_allocated(view(&words), span(&out))
            } | { status = LRAT_MALFORMED }
            released_words: c.Ptr = c.disown(words)
            released_body: c.Ptr = c.disown(body)
          } | { }
          free(words_raw)
          free(bytes_raw)
        }
      } | { }
      } | { status = LRAT_MALFORMED }
    } | { status = LRAT_MALFORMED }
    free(chunk_raw)
  } | { }
  write_byte(u8(108))
  write_byte(u8(114))
  write_byte(u8(97))
  write_byte(u8(116))
  write_byte(u8(32))
  write_u32(status)
  write_byte(u8(32))
  write_u32(out[u32(1)])
  write_byte(u8(32))
  write_u32(out[u32(2)])
  write_byte(u8(10))
  0
}

// Validate framing before parse_files or solve_stream can form a view. The
// source parser and problem validator retain their separate semantic duties.
stream_frame_valid: (data: []u32, count: u32, max_terms: u32): Bool {
  ok: Bool = len(data) >= u32(2)
  off: u32 = 2
  files: u32 = ok ? { data[u32(1)] } | { u32(0) }
  arena: u64 = u64(1) + u64(files) * u64(3)
  f: u32 = 0
  while f < files && ok {
    ok = off < len(data)
    ok ? {
      nbytes: u32 = data[off]
      off = off + u32(1)
      nwords: u64 = (u64(nbytes) + u64(3)) / u64(4)
      arena = arena + u64(nbytes) * u64(16) + u64(16384)
      ok = nwords <= u64(len(data) - off) && arena <= u64(1073741823)
      ok ? { off = off + u32_trunc_u64(nwords) } | { }
    } | { }
    f = f + u32(1)
  }
  i: u32 = 0
  while i < count && ok {
    ok = off < len(data)
    ok ? {
      variants: u32 = data[off]
      off = off + u32(1)
      v: u32 = 0
      while v < variants && ok {
        ok = off < len(data)
        ok ? {
          words: u32 = data[off]
          off = off + u32(1)
          ok = words >= HEADER_WORDS && words <= len(data) - off
          ok ? {
            ok = data[off] <= max_terms
            off = off + words
          } | { }
        } | { }
        v = v + u32(1)
      }
      ok = ok && off < len(data)
      ok ? {
        nbytes: u32 = data[off]
        off = off + u32(1)
        nwords: u64 = (u64(nbytes) + u64(3)) / u64(4)
        ok = nwords <= u64(len(data) - off)
        ok ? { off = off + u32_trunc_u64(nwords) } | { }
      } | { }
    } | { }
    i = i + u32(1)
  }
  ok && off == len(data)
}

// Header admission precedes every data-dependent allocation and layout.
// The private caller supplies a fully read four-word header.
stream_header_valid: (h: []u32): Bool {
  terms: u32 = h[u32(1)] > u32(131072) ? { h[u32(1)] } | { u32(131072) }
  h[u32(3)] >= u32(2) && h[u32(3)] <= u32(1073741823) && h[u32(0)] <= h[u32(3)] && bdd_allocation_fits(h[u32(2)], terms, u32(1))
}

// Called only after both framing checks; all raw allocations are admitted
// together before creating owners, and every successful allocation is freed.
stream_solve_admitted: (data: []u32, count: u32, max_terms: u32, budget: u32, slot: u32): i32 {
  lowered_terms: u32 = 131072
  terms_cap: u32 = max_terms > lowered_terms ? { max_terms } | { lowered_terms }
  l: Layout = layout_for(budget, terms_cap)
  lw: Lower = lower_layout(lowered_terms, u32(64))
  ser: Ser = ser_layout(u32(65536), u32(131072))
  par: Par = par_layout()
  arena_words: u32 = files_arena_words(data)
  table_raw: c.Ptr = malloc(c.Size(l.total * u32(4)))
  work_raw: c.Ptr = malloc(c.Size(lw.total * u32(4)))
  built_raw: c.Ptr = malloc(c.Size(lw.built_total * u32(4)))
  ser_raw: c.Ptr = malloc(c.Size(ser.total * u32(4)))
  out_raw: c.Ptr = malloc(c.Size(ser.out_total * u32(4)))
  par_raw: c.Ptr = malloc(c.Size(par.total * u32(4)))
  arena_raw: c.Ptr = malloc(c.Size(arena_words * u32(4)))
  code: i32 = 3
  table_raw != c.null() && work_raw != c.null() && built_raw != c.null() && ser_raw != c.null() && out_raw != c.null() && par_raw != c.null() && arena_raw != c.null() ? {
    unsafe {
      tables: Buffer[u32] = c.own[u32](arena_raw, arena_words)
      theorems_at: u32 = parse_files(par, par_raw, data, span(&tables))
      solve_stream(l, lw, ser, ser_raw, out_raw, data, view(&tables), theorems_at, table_raw, work_raw, built_raw, count, slot, budget)
      released: c.Ptr = c.disown(tables)
      code = i32(0)
    }
  } | { }
  free(arena_raw)
  free(par_raw)
  free(out_raw)
  free(ser_raw)
  free(built_raw)
  free(work_raw)
  free(table_raw)
  code
}

stream_main: (): i32 {
  flag: c.Ptr = c_getenv(c.cstr("OAK_SOLVER_CANCEL_FD\0"))
  unsafe {
    value: []u8 = c.borrow_string(flag)
    stream_cancel_enabled = len(value) == u32(1) && value[u32(0)] == u8(51)
  }
  slot: u32 = variant_slot()
  code: i32 = 3
  chunk_raw: c.Ptr = malloc(c.Size(CHUNK))
  chunk_raw != c.null() ? {
    header_bytes: [16]u8
    h: [4]u32
    header_ok: Bool = read_fully(chunk_raw, span(&header_bytes), u32(16))
    code = i32(2)
    header_ok ? {
      words_of(view(&header_bytes), span(&h), u32(4))
      stream_header_valid(view(&h)) ? {
        total: u32 = h[u32(3)]
        bytes_raw: c.Ptr = malloc(c.Size(total * u32(4)))
        words_raw: c.Ptr = malloc(c.Size(total * u32(4)))
        code = i32(3)
        bytes_raw != c.null() && words_raw != c.null() ? {
          unsafe {
            problem_bytes: Buffer[u8] = c.own[u8](bytes_raw, total * u32(4))
            stream: Buffer[u32] = c.own[u32](words_raw, total)
            words_ok: Bool = read_fully(chunk_raw, span(&problem_bytes), total * u32(4))
            words_ok = words_ok && u64(c_read(c.Int(0), chunk_raw, c.Size(1))) == u64(0)
            code = i32(2)
            words_ok ? {
              words_of(view(&problem_bytes), span(&stream), total)
              stream_frame_valid(view(&stream), h[u32(0)], h[u32(1)]) ? {
                code = stream_solve_admitted(view(&stream), h[u32(0)], h[u32(1)], h[u32(2)], slot)
              } | { }
            } | { }
            released_words: c.Ptr = c.disown(stream)
            released_bytes: c.Ptr = c.disown(problem_bytes)
          }
        } | { }
        free(words_raw)
        free(bytes_raw)
      } | { }
    } | { }
    free(chunk_raw)
  } | { }
  code
}

// solve_stream walks the theorems of the stream (from theorems_at, after
// the files): per theorem the Go-lowered variants and the theorem's name.
// With source files parsed, slots 0, 1, and 2 find the theorem in a
// file's tree, serialize it, lower the syntax table in Oak under the
// interleaved, blocked, and control-first orders, and solve, and slot k
// solves Go-lowered variant k - 3; without files, slot k solves variant k.
solve_stream: (l: Layout, lw: Lower, ser: Ser, ser_raw: c.Ptr, out_raw: c.Ptr, data: []u32, arena: []u32, theorems_at: u32, table_raw: c.Ptr, work_raw: c.Ptr, built_raw: c.Ptr, count: u32, slot: u32, budget: u32): () {
  off: u32 = theorems_at
  cases: u32 = data[u32(0)]
  nfiles: u32 = arena[u32(0)]
  i: u32 = 0
  while i < count {
    variants: u32 = data[off]
    off = off + u32(1)
    variant_start: u32 = off
    j: u32 = 0
    while j < variants {
      words: u32 = data[off]
      off = off + u32(1)
      off = off + words
      j = j + u32(1)
    }
    name_bytes: u32 = data[off]
    off = off + u32(1)
    name_words: u32 = (name_bytes + u32(3)) / u32(4)
    name_start: u32 = off
    off = off + name_words
    stream_cancel_index = i
    stream_cancelled = false
    stream_cancel_ticks = u32(0)
    !cancel_poll() ? {
    shift: u32 = nfiles > u32(0) ? { u32(3) } | { u32(0) }
    (nfiles > u32(0) && slot < u32(3)) ? {
      where: [4]u32
      none: [1]u32
      find_theorem(arena, subslice(data, name_start, name_words), name_bytes, span(&where)) ? {
        n_syn: u32 = serialize_in_oak(ser, ser_raw, out_raw, subslice(arena, where[u32(0)], where[u32(1)]), where[u32(2)])
        n_syn < u32(0x80000000) ? { lower_serialized(l, lw, ser, ser_raw, table_raw, work_raw, built_raw, out_raw, n_syn, budget, slot, i, cases) } | {
          report(i, STATUS_UNSUPPORTED, NONE - n_syn, u32(1), view(&none), u32(0))
        }
      } | {
        // No file parsed declares the theorem (a generated obligation, or
        // a file outside the parser's subset: its reason, else 400).
        report(i, STATUS_UNSUPPORTED, where[u32(3)] == u32(0) ? { u32(400) } | { where[u32(3)] }, u32(1), view(&none), u32(0))
      }
    } | {
      want: u32 = slot - shift
      k: u32 = 0
      at: u32 = variant_start
      while k < variants {
        words_k: u32 = data[at]
        at = at + u32(1)
        k == want ? { solve_variant(l, table_raw, subslice(data, at, words_k), i) } | { }
        at = at + words_k
        k = k + u32(1)
      }
    }
    } | { }
    // A winner must reach the parent before this slot starts the next job.
    write_flush()
    i = i + u32(1)
  }
}
`

// oakSolverBinary caches the host solver by the contents of its inputs.
// This is a development cache, not signed release provenance: system headers,
// libraries, and the C compiler's own subordinate tools remain build inputs.
func oakSolverBinary() (string, error) {
	exe, err := os.Executable()
	if err != nil {
		return "", err
	}
	compilerIdentity, err := oakSolverFileDigest(exe)
	if err != nil {
		return "", fmt.Errorf("oak solver compiler identity: %w", err)
	}
	host := oaktarget.Host()
	drv, err := toolchain.Resolve(host, toolchain.Options{}, nil, nil)
	if err != nil {
		return "", err
	}
	ccIdentity, err := oakSolverFileDigest(drv.Path)
	if err != nil {
		return "", fmt.Errorf("oak solver C compiler identity: %w", err)
	}
	native := os.Getenv("OAK_SOLVER_NATIVE") != ""
	sources := map[string]string{"oak.mod": "module oak.prove.solver\noak 0.1.0\n", "bdd.oak": oakSolverSource, "lower.oak": oakLoweringSource, "syntax.oak": oakSyntaxSource, "tree.oak": oakTreeSource, "protocol.oak": oakProtocolSource, "shell.oak": oakShellSource, "lean.oak": oakLeanSource, "explore.oak": oakExploreSource, "witness.oak": oakWitnessSource, "driver.oak": oakDriverHelpersSource, "lrat.oak": oakLRATSource, "lrat.arm64.oakasm": oakLRATArm64Source, "lrat.rv64.oakasm": oakLRATRV64Source, "sat.oak": oakSATSource, "model.oak": oakModelSource, "cnf.oak": oakCNFSource, "certify.oak": oakCertifySource, "main.oak": oakSolverDriverSource}
	key, err := oakSolverCacheKey(compilerIdentity, ccIdentity, host, drv, native, sources)
	if err != nil {
		return "", err
	}
	dir := filepath.Join(os.TempDir(), "oak-solver-"+key)
	return oakSolverCachedBinary(dir, key, func(work, binary string) error {
		for name, text := range sources {
			if err := os.WriteFile(filepath.Join(work, name), []byte(text), 0o600); err != nil {
				return err
			}
		}
		comp := compiler.New().WithPackageDir(work)
		if native {
			comp = comp.WithNativeBodies()
		}
		if err := compileBinary(comp, binary, defaultAsmMode(host), host, ""); err != nil {
			return fmt.Errorf("oak solver: %w", err)
		}
		return nil
	})
}

func oakSolverCacheKey(compilerIdentity, ccIdentity string, host oaktarget.Target, drv toolchain.Driver, native bool, sources map[string]string) (string, error) {
	// Handwritten asm units go through verification even when the solver's
	// Oak bodies use the C backend. Native-body selection and optimizer
	// settings additionally affect which machine code a native build emits.
	settings := map[string]string{
		"OAK_VERIFY_ONLY":   os.Getenv("OAK_VERIFY_ONLY"),
		"OAK_VERIFY_OFF":    os.Getenv("OAK_VERIFY_OFF"),
		"OAK_VERIFY_BUDGET": os.Getenv("OAK_VERIFY_BUDGET"),
	}
	if native {
		for _, name := range []string{"OAK_NATIVE_ONLY", "OAK_NATIVE_LOOP_RESULT_HOMES", "OAK_NATIVE_UNROLL_SMALL", "OAK_OPT_BEAM", "OAK_OPT_SKIP"} {
			settings[name] = os.Getenv(name)
		}
	}
	// JSON gives unambiguous field boundaries and sorts source-map keys.
	inputs, err := json.Marshal(struct {
		Version                          string
		Compiler, CCompiler, Target, Asm string
		Driver                           toolchain.Driver
		Flags                            []string
		Native                           bool
		Settings                         map[string]string
		Sources                          map[string]string
	}{"oak-solver-cache-v3", compilerIdentity, ccIdentity, host.String(), defaultAsmMode(host), drv, ccArgs(), native, settings, sources})
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256(inputs)
	return hex.EncodeToString(sum[:]), nil
}

func oakSolverFileDigest(path string) (string, error) {
	f, err := os.Open(path)
	if err != nil {
		return "", err
	}
	defer f.Close()
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return "", err
	}
	return hex.EncodeToString(h.Sum(nil)), nil
}

type oakSolverCacheManifest struct {
	Key    string `json:"key"`
	Digest string `json:"sha256"`
}

// Serializes callers in one process; other processes build in unique private
// directories and publish content-named binaries before the manifest. A crash
// or a competing publication can therefore never expose a partial binary.
var oakSolverCacheMu sync.Mutex

func oakSolverCachedBinary(dir, key string, build func(string, string) error) (string, error) {
	oakSolverCacheMu.Lock()
	defer oakSolverCacheMu.Unlock()
	manifestPath := filepath.Join(dir, "manifest.json")
	if data, err := os.ReadFile(manifestPath); err == nil {
		var manifest oakSolverCacheManifest
		if json.Unmarshal(data, &manifest) == nil && manifest.Key == key {
			digest, err := hex.DecodeString(manifest.Digest)
			if err == nil && len(digest) == sha256.Size && hex.EncodeToString(digest) == manifest.Digest {
				binary := filepath.Join(dir, "solver-"+manifest.Digest)
				if info, err := os.Lstat(binary); err == nil && info.Mode().IsRegular() && info.Mode().Perm()&0o111 != 0 {
					if actual, err := oakSolverFileDigest(binary); err == nil && actual == manifest.Digest {
						return binary, nil
					}
				}
			}
		}
	}
	if err := os.MkdirAll(dir, 0o700); err != nil {
		return "", err
	}
	work, err := os.MkdirTemp(dir, "build-")
	if err != nil {
		return "", err
	}
	defer os.RemoveAll(work)
	staging := filepath.Join(work, "solver")
	if err := build(work, staging); err != nil {
		return "", err
	}
	info, err := os.Lstat(staging)
	if err != nil {
		return "", err
	}
	if !info.Mode().IsRegular() || info.Mode().Perm()&0o111 == 0 {
		return "", fmt.Errorf("oak solver: build did not produce an executable file")
	}
	digest, err := oakSolverFileDigest(staging)
	if err != nil {
		return "", err
	}
	binary := filepath.Join(dir, "solver-"+digest)
	if err := os.Rename(staging, binary); err != nil {
		return "", err
	}
	data, err := json.Marshal(oakSolverCacheManifest{Key: key, Digest: digest})
	if err != nil {
		return "", err
	}
	stagedManifest := filepath.Join(work, "manifest.json")
	if err := os.WriteFile(stagedManifest, data, 0o600); err != nil {
		return "", err
	}
	if err := os.Rename(stagedManifest, manifestPath); err != nil {
		return "", err
	}
	return binary, nil
}

// encodeProblems writes the problems file the driver reads.
func encodeProblems(theorems []oakTheorem, sources [][]byte, cases, budget int) []byte {
	packed := func(b []byte) []uint32 {
		out := make([]uint32, (len(b)+3)/4)
		for i, c := range b {
			out[i/4] |= uint32(c) << (8 * uint(i%4))
		}
		return out
	}
	maxTerms, total := 1, 2
	for _, src := range sources {
		total += 1 + (len(src)+3)/4
	}
	for _, th := range theorems {
		total += 2 + (len(th.Name)+3)/4
		for _, p := range th.Problems {
			total += 1 + len(p.Words)
			if p.Terms > maxTerms {
				maxTerms = p.Terms
			}
		}
	}
	words := make([]uint32, 0, 4+total)
	words = append(words, uint32(len(theorems)), uint32(maxTerms), uint32(budget), uint32(total))
	// The cases bound of the exhaustive rung, then the files: the count,
	// then per file its byte count and bytes.
	words = append(words, uint32(cases), uint32(len(sources)))
	for _, src := range sources {
		words = append(words, uint32(len(src)))
		words = append(words, packed(src)...)
	}
	for _, th := range theorems {
		words = append(words, uint32(len(th.Problems)))
		for _, p := range th.Problems {
			words = append(words, uint32(len(p.Words)))
			words = append(words, p.Words...)
		}
		words = append(words, uint32(len(th.Name)))
		words = append(words, packed([]byte(th.Name))...)
	}
	buf := make([]byte, 4*len(words))
	for i, w := range words {
		binary.LittleEndian.PutUint32(buf[4*i:], w)
	}
	return buf
}

// runOakSolver solves every theorem's problems with the Oak solver: the
// problems go to a file, and one process per order slot (chosen by
// OAK_SOLVER_VARIANT) works through them, each theorem taking the first
// verdict within budget among its own slots — the race the Go decider
// runs across goroutines, run across processes, so a theorem that is
// small under one order is decided in that order's time and the others
// are stopped.
// oakTheorem is one pending theorem: its name (the parser written in Oak
// finds it in the streamed source files) and its Go-lowered problems, one
// per variable order.
type oakTheorem struct {
	Name     string
	Problems []asm.Problem
}

// oakOrders is the number of variable orders the Oak lowering races when
// a theorem has a syntax table (interleaved, blocks, control), in slots
// 0 to 2, the Go-lowered variants following.
const oakOrders = 3

// slots is the number of solver processes the theorem's verdict can come
// from: its Go-lowered variants, plus the Oak lowering's orders when it
// applies.
// slots is the number of solver slots a theorem occupies: the Oak
// lowering's three orders when source files are streamed, then the
// Go-lowered variants.
func (th oakTheorem) slots(withSources bool) int {
	if withSources {
		return len(th.Problems) + oakOrders
	}
	return len(th.Problems)
}

func runOakSolver(theorems []oakTheorem, sources [][]byte, cases, budget int) ([]prove.SolverVerdict, error) {
	return runOakSolverContext(context.Background(), theorems, sources, cases, budget)
}

func runOakSolverContext(ctx context.Context, theorems []oakTheorem, sources [][]byte, cases, budget int) ([]prove.SolverVerdict, error) {
	if len(theorems) == 0 {
		return nil, nil
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	solver, err := oakSolverBinary()
	if err != nil {
		return nil, err
	}
	return runOakSolverProcess(ctx, solver, theorems, sources, cases, budget)
}

func runOakSolverProcess(ctx context.Context, solver string, theorems []oakTheorem, sources [][]byte, cases, budget int) ([]prove.SolverVerdict, error) {
	withSources := len(sources) > 0
	if len(theorems) == 0 {
		return nil, nil
	}
	ctx, cancel := context.WithCancel(ctx)
	defer cancel()
	cancellation, err := os.CreateTemp("", "oak-cancel-*")
	if err != nil {
		return nil, err
	}
	defer os.Remove(cancellation.Name())
	defer cancellation.Close()
	if err := cancellation.Truncate(int64(len(theorems))); err != nil {
		return nil, err
	}
	readCancellation, err := os.Open(cancellation.Name())
	if err != nil {
		return nil, err
	}
	defer readCancellation.Close()
	encoded := encodeProblems(theorems, sources, cases, budget)
	if os.Getenv("OAK_SOLVER_KEEP") != "" {
		kept := filepath.Join(os.TempDir(), fmt.Sprintf("oak-problems-%d.bin", os.Getpid()))
		_ = os.WriteFile(kept, encoded, 0o644)
		fmt.Fprintf(os.Stderr, "oak solver: keeping %s (binary %s)\n", kept, solver)
	}
	slots := 1
	for _, th := range theorems {
		if th.slots(withSources) > slots {
			slots = th.slots(withSources)
		}
	}
	type line struct {
		slot int
		text string
	}
	lines := make(chan line, 64)
	var processes []*exec.Cmd
	var readers sync.WaitGroup
	// Also runs on partial startup failure. Readers cannot remain blocked on
	// a full output channel after cancellation, and every child is reaped.
	defer func() {
		cancel()
		for _, run := range processes {
			_ = run.Process.Kill()
		}
		readers.Wait()
		for _, run := range processes {
			_ = run.Wait()
		}
	}()
	for slot := 0; slot < slots; slot++ {
		run := exec.CommandContext(ctx, solver)
		run.Env = append(os.Environ(), fmt.Sprintf("OAK_SOLVER_VARIANT=%d", slot), "OAK_SOLVER_CANCEL_FD=3")
		run.ExtraFiles = []*os.File{readCancellation}
		run.Stdin = bytes.NewReader(encoded)
		run.Stderr = os.Stderr
		out, err := run.StdoutPipe()
		if err != nil {
			return nil, err
		}
		if err := run.Start(); err != nil {
			return nil, fmt.Errorf("oak solver: %v", err)
		}
		processes = append(processes, run)
		readers.Add(1)
		go func(slot int, out io.Reader) {
			defer readers.Done()
			scanner := bufio.NewScanner(out)
			scanner.Buffer(make([]byte, 0, 1<<16), 1<<24)
			for scanner.Scan() {
				select {
				case lines <- line{slot, scanner.Text()}:
				case <-ctx.Done():
					return
				}
			}
		}(slot, out)
	}
	go func() {
		readers.Wait()
		close(lines)
	}()
	verdicts := make([]prove.SolverVerdict, len(theorems))
	settled := make([]bool, len(theorems))
	seen := make([][]bool, len(theorems))
	for i := range seen {
		seen[i] = make([]bool, slots)
	}
	answered := make([]int, len(theorems)) // applicable slots heard from
	failing := make([]int, len(theorems))  // 2 exceeded, 3 unsupported among them
	oakLoweringDone := make([]bool, len(theorems))
	oakPending := make([]int, len(theorems)) // Oak orders yet to answer
	held := make([]*prove.SolverVerdict, len(theorems))
	remaining := len(theorems)
	var firstErr error
	for l := range lines {
		if strings.HasPrefix(l.text, "D ") || strings.HasPrefix(l.text, "S ") {
			if dump := os.Getenv("OAK_SOLVER_DUMP"); dump != "" {
				f, _ := os.OpenFile(dump, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o644)
				if f != nil {
					fmt.Fprintf(f, "slot %d %s\n", l.slot, l.text)
					f.Close()
				}
			}
			continue
		}
		if os.Getenv("OAK_SOLVER_TRACE") != "" {
			fmt.Fprintf(os.Stderr, "oak solver slot %d: %s\n", l.slot, l.text)
		}
		v, index, err := parseOakVerdict(l.text)
		if err != nil {
			if firstErr == nil {
				firstErr = err
			}
			continue
		}
		// A slot the theorem has no variant for reports the budget exceeded
		// as a placeholder; only its own slots count.
		if index < 0 || index >= len(theorems) || settled[index] || l.slot >= theorems[index].slots(withSources) {
			continue
		}
		if seen[index][l.slot] {
			continue
		}
		seen[index][l.slot] = true
		answered[index]++
		hasSyntax := withSources
		isOak := hasSyntax && l.slot < oakOrders
		v.Winner = l.slot
		if hasSyntax {
			// Slots 0 to 2 are the Oak lowering's orders; the Go-lowered
			// variants follow.
			v.Winner = l.slot - oakOrders
		}
		if isOak {
			v.Winner = l.slot // the order
			if oakPending[index] == 0 {
				oakPending[index] = oakOrders
			}
		}
		// 4: a witness input trapped; 5 and 7: the exhaustive rung decided or
		// refuted; 6: the exhaustive rung's evaluation failed (the Go
		// interpreter's to explain, a decided verdict for the race).
		decided := v.Status == 0 || v.Status == 1 || v.Status == 4 || v.Status == 5 || v.Status == 6 || v.Status == 7
		switch {
		case decided && (!hasSyntax || isOak || oakLoweringDone[index]):
			// The Oak lowering's verdict is preferred when it applies: a
			// Go-lowered verdict stands only once every Oak order has
			// answered without deciding.
			verdicts[index] = v
			settled[index] = true
			remaining--
		case decided:
			// A Go-lowered verdict ahead of the Oak lowering: held until the
			// Oak lowering's orders have answered.
			held[index] = &v
		default:
			// Unsupported outranks exceeded: the Go decider is then asked.
			if v.Status == 3 || failing[index] == 0 {
				failing[index] = v.Status
			}
			if isOak {
				oakPending[index]--
				if oakPending[index] == 0 {
					oakLoweringDone[index] = true
					if h := held[index]; h != nil {
						verdicts[index] = *h
						settled[index] = true
						remaining--
					}
				}
			}
			if !settled[index] && answered[index] == theorems[index].slots(withSources) {
				verdicts[index] = prove.SolverVerdict{Status: failing[index], Winner: -1}
				settled[index] = true
				remaining--
			}
		}
		if settled[index] {
			// This selects a race result, not proof admission. All existing Go
			// replay, certificate and model checks still run at their call sites.
			if _, err := cancellation.WriteAt([]byte{1}, int64(index)); err != nil {
				return nil, err
			}
		}
		if remaining == 0 {
			break
		}
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if remaining != 0 {
		if firstErr != nil {
			return nil, firstErr
		}
		return nil, fmt.Errorf("oak solver: %d theorems without a verdict", remaining)
	}
	return verdicts, nil
}

// parseOakVerdict reads one `index status nodes lowered count vars...` line.
func parseOakVerdict(text string) (prove.SolverVerdict, int, error) {
	// index status nodes lowered count vars... names...: the names are the
	// leaves of a theorem lowered in Oak, as its serializer sorted them.
	fields := strings.Fields(text)
	if len(fields) < 5 {
		return prove.SolverVerdict{}, -1, fmt.Errorf("oak solver: unreadable verdict %q", text)
	}
	var numbers []int
	for _, f := range fields[:5] {
		n, err := strconv.Atoi(f)
		if err != nil {
			return prove.SolverVerdict{}, -1, fmt.Errorf("oak solver: unreadable verdict %q", text)
		}
		numbers = append(numbers, n)
	}
	index, status, nodes, lowered, listed := numbers[0], numbers[1], numbers[2], numbers[3], numbers[4]
	if listed < 0 || len(fields) < 5+listed {
		return prove.SolverVerdict{}, -1, fmt.Errorf("oak solver: unreadable verdict %q", text)
	}
	v := prove.SolverVerdict{Status: status, Nodes: nodes, Lowered: lowered != 0}
	for _, f := range fields[5 : 5+listed] {
		x, err := strconv.Atoi(f)
		if err != nil {
			return prove.SolverVerdict{}, -1, fmt.Errorf("oak solver: unreadable verdict %q", text)
		}
		v.Vars = append(v.Vars, uint32(x))
	}
	v.LeafNames = append(v.LeafNames, fields[5+listed:]...)
	return v, index, nil
}

// OakLRATVerdict is what the checker written in Oak reported: its status
// (0 accepted; the codes are lrat.oak's) and the steps it counted.
type OakLRATVerdict struct {
	Status               int
	Additions, Deletions int
}

func checkOakLRATAllocationBounds(words []uint32) error {
	if len(words) < 8 {
		return fmt.Errorf("oak lrat checker: record has no complete header")
	}
	if uint64(words[1]) > uint64(len(words)) {
		return fmt.Errorf("oak lrat checker: %d declared variables are disproportionate to %d encoded words", words[1], len(words))
	}
	return nil
}

// runOakLRAT checks a certificate with the checker written in Oak
// (prove/solver/lrat.oak) inside the compiled solver binary, the encoded
// words on its standard input.
func runOakLRAT(formula, certificate string) (OakLRATVerdict, error) {
	words, err := prove.EncodeLRATWords(formula, certificate)
	if err != nil {
		return OakLRATVerdict{}, err
	}
	if err := checkOakLRATAllocationBounds(words); err != nil {
		return OakLRATVerdict{}, err
	}
	solver, err := oakSolverBinary()
	if err != nil {
		return OakLRATVerdict{}, err
	}
	encoded := make([]byte, 4*len(words))
	for i, w := range words {
		binary.LittleEndian.PutUint32(encoded[4*i:], w)
	}
	run := exec.Command(solver)
	run.Env = append(os.Environ(), "OAK_SOLVER_MODE=lrat")
	run.Stdin = bytes.NewReader(encoded)
	run.Stderr = os.Stderr
	out, err := run.Output()
	if err != nil {
		return OakLRATVerdict{}, fmt.Errorf("oak lrat checker: %v", err)
	}
	var verdict OakLRATVerdict
	if _, err := fmt.Sscanf(strings.TrimSpace(string(out)), "lrat %d %d %d", &verdict.Status, &verdict.Additions, &verdict.Deletions); err != nil {
		return OakLRATVerdict{}, fmt.Errorf("oak lrat checker: unreadable verdict %q", strings.TrimSpace(string(out)))
	}
	return verdict, nil
}

// OakSATBudget is the conflict budget passed by default: zero, which the
// solver scales with the obligation (sat_conflicts in prove/solver/sat.oak:
// 200,000 or 100 per clause, whichever is larger); `oak prove --conflicts N`
// sets a flat budget instead.
const OakSATBudget = 0

// runOakSAT solves the obligation with the SAT solver written in Oak
// (prove/solver/sat.oak) inside the compiled solver binary: the clauses go
// in as words, the certificate lines, verdict, and model come back as text
// parsed like an external solver's (prove.ParseSolverOutput).
func runOakSAT(cnf asm.CNF) (prove.SATOutcome, error) {
	return runOakSATWithin(cnf, OakSATBudget)
}

// runOakSATWithin is runOakSAT under a conflict budget of the caller's
// (`oak prove --conflicts N`).
func runOakSATWithin(cnf asm.CNF, budget int) (prove.SATOutcome, error) {
	encoded, err := encodeOakSATInput(cnf, budget)
	if err != nil {
		return prove.SATOutcome{}, err
	}
	solver, err := oakSolverBinary()
	if err != nil {
		return prove.SATOutcome{}, err
	}
	run := exec.Command(solver)
	run.Env = append(os.Environ(), "OAK_SOLVER_MODE=sat")
	run.Stdin = bytes.NewReader(encoded)
	run.Stderr = os.Stderr
	out, err := run.Output()
	if err != nil {
		return prove.SATOutcome{}, fmt.Errorf("oak sat solver: %v", err)
	}
	return prove.ParseSolverOutput(string(out), true)
}

func encodeOakSATInput(cnf asm.CNF, budget int) ([]byte, error) {
	words, err := prove.EncodeLRATWords(cnf.Text, "")
	if err != nil {
		return nil, err
	}
	// The reader adds one slot to each capacity before laying out the arena.
	clauses := 8*uint64(words[2]) + 65536
	store := 64*uint64(words[6]) + 1<<20
	if clauses >= math.MaxUint32 || store >= math.MaxUint32 || budget < 0 || uint64(budget) > math.MaxUint32 ||
		uint64(len(words)) > math.MaxUint32/4 || len(words) > math.MaxInt/4 {
		return nil, fmt.Errorf("Oak SAT frame exceeds the supported capacity")
	}
	words[5], words[6], words[7] = uint32(clauses), uint32(store), uint32(budget)
	encoded := make([]byte, 4*len(words))
	for i, w := range words {
		binary.LittleEndian.PutUint32(encoded[4*i:], w)
	}
	return encoded, nil
}

// OakClauseRun is what the clause engine written in Oak and the solver
// behind it reported for one problem: the formula as DIMACS, the input
// variables mapped back to the blaster's, a constant fold of the
// obligation (1 proven, 2 refuted, 0 neither), and the solver's outcome.
type OakClauseRun struct {
	Formula   string
	Variables int
	Clauses   int
	Inputs    map[int]uint32
	Constant  int
	Outcome   prove.SATOutcome
	// Record is the certificate as the solver recorded it (the checkers'
	// word protocol), read from the file the run named; OakCheck is the
	// verdict of the checker written in Oak over that record, in the
	// solver's process.
	Record   []uint32
	OakCheck OakLRATVerdict
	Checked  bool
}

// runOakClauses lowers a problem to clauses in Oak (prove/solver/cnf.oak)
// and solves them in the same process (prove/solver/sat.oak), reading back
// the formula, the certificate, and the verdict.
func runOakClauses(problem asm.Problem) (OakClauseRun, error) {
	return runOakClausesWithin(problem, OakSATBudget)
}

// runOakClausesWithin is runOakClauses under a conflict budget of the
// caller's.
func runOakClausesWithin(problem asm.Problem, budget int) (OakClauseRun, error) {
	solver, err := oakSolverBinary()
	if err != nil {
		return OakClauseRun{}, err
	}
	clauseWords := uint32(problem.Terms)*6144 + 65536
	words := append([]uint32{uint32(len(problem.Words)), uint32(asm.NodeBudget), clauseWords, uint32(budget)}, problem.Words...)
	encoded := make([]byte, 4*len(words))
	for i, w := range words {
		binary.LittleEndian.PutUint32(encoded[4*i:], w)
	}
	recordFile, err := os.CreateTemp("", "oak-record-")
	if err != nil {
		return OakClauseRun{}, err
	}
	recordPath := recordFile.Name()
	recordFile.Close()
	defer os.Remove(recordPath)
	run := exec.Command(solver)
	run.Env = append(os.Environ(), "OAK_SOLVER_MODE=cnf", "OAK_RECORD_FILE="+recordPath)
	run.Stdin = bytes.NewReader(encoded)
	run.Stderr = os.Stderr
	out, err := run.Output()
	if err != nil {
		return OakClauseRun{}, fmt.Errorf("oak clause engine: %v", err)
	}
	result := OakClauseRun{Inputs: map[int]uint32{}}
	var formula, rest strings.Builder
	scanner := bufio.NewScanner(bytes.NewReader(out))
	scanner.Buffer(make([]byte, 0, 1<<16), 1<<26)
	for scanner.Scan() {
		line := scanner.Text()
		switch {
		case strings.HasPrefix(line, "p cnf "):
			formula.WriteString(line)
			formula.WriteByte('\n')
			fmt.Sscanf(line, "p cnf %d %d", &result.Variables, &result.Clauses)
		case strings.HasPrefix(line, "f "):
			formula.WriteString(line[2:])
			formula.WriteByte('\n')
		case strings.HasPrefix(line, "i "):
			var node int
			var variable uint32
			if _, err := fmt.Sscanf(line, "i %d %d", &node, &variable); err == nil {
				result.Inputs[node] = variable
			}
		case strings.HasPrefix(line, "s CONSTANT "):
			fmt.Sscanf(line, "s CONSTANT %d", &result.Constant)
		case strings.HasPrefix(line, "lrat "):
			if _, err := fmt.Sscanf(line, "lrat %d %d %d", &result.OakCheck.Status, &result.OakCheck.Additions, &result.OakCheck.Deletions); err == nil {
				result.Checked = true
			}
		default:
			rest.WriteString(line)
			rest.WriteByte('\n')
		}
	}
	result.Formula = formula.String()
	if result.Constant != 0 {
		return result, nil
	}
	outcome, err := prove.ParseSolverOutput(rest.String(), true)
	if err != nil {
		return result, err
	}
	result.Outcome = outcome
	if outcome.Unsatisfiable {
		if encoded, err := os.ReadFile(recordPath); err == nil && len(encoded) >= 32 && len(encoded)%4 == 0 {
			result.Record = make([]uint32, len(encoded)/4)
			for i := range result.Record {
				result.Record[i] = binary.LittleEndian.Uint32(encoded[4*i:])
			}
		}
	}
	return result, nil
}
