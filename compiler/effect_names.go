package compiler

// The effect vocabulary (docs/spec/60-effects-allocation.md section 2c).
// An effect is a name, and a clause that names an effect nothing in the
// build can perform checks nothing: `forbids { Host.Wirte }` passes over a
// function that writes to the host. So the names a build may use are
// closed. A name is declared when the language defines it, when it is one
// of the standard library's classes, or when the effects clause of a
// declaration in the build names it; a forbids clause and an effect row on
// a function type may name declared effects only.

import (
	"fmt"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/typechecker"
)

// libraryEffects are the classes the standard library's foreign bindings
// declare and the language does not define. A core that imports no native
// edge of the library still forbids them
// (docs/notes/host-capabilities-2026-11.md), so they cannot depend on which
// packages a build imports. TestWellKnownEffectsCoverTheStandardLibrary
// holds the list to the library's clauses.
var libraryEffects = []string{
	"Host.Entropy",
	"Host.Read",
	"Host.Write",
	"Memory.Free",
}

// wellKnownEffects are the classes declared in every build, sorted: the
// effects of the language and libraryEffects. The language's are read from
// the table that defines them (semir.EffectClasses), which the constructors
// of the semantic IR build their effects from, so a class the compiler can
// attribute to an operation is a name a clause can write. A second list
// here once fell behind that table and `forbids { Memory.MMIOWrite }` was
// refused. A clause writes the class and never an instance
// (docs/spec/60-effects-allocation.md section 2c): `Memory.MMIOWrite`
// covers `Memory.MMIOWrite[u32]` and every other carrier.
var wellKnownEffects = func() []string {
	listed := map[string]bool{}
	var names []string
	add := func(name string) {
		if !listed[name] {
			listed[name] = true
			names = append(names, name)
		}
	}
	for _, class := range semir.EffectClasses() {
		add(class.String())
	}
	for _, name := range libraryEffects {
		add(name)
	}
	sort.Strings(names)
	return names
}()

// effectUse is one effect name written where a declared effect is required.
type effectUse struct {
	name  *ast.EffectName
	where string
}

// readEffectNames reports every effect name in a forbids clause or in the
// effect row of a function type that the program does not declare
// (docs/spec/60-effects-allocation.md section 2c), and whether any function
// type carries a row, which is what makes the row checks of section 2a run.
// It reads the program as written, before specialization: a generic
// function declares and uses names whether or not anything instantiates it.
func readEffectNames(program *ast.Program) (undeclared []*diagnostic.Diagnostic, rows bool) {
	declared := map[string]bool{}
	for _, name := range wellKnownEffects {
		declared[name] = true
	}
	var uses []effectUse
	walkNodes(program, func(n ast.Node) {
		switch v := n.(type) {
		case *ast.FunctionStatement:
			// The effects clause of a function, a method, an extern or an
			// asm-backed declaration is where a class enters the program:
			// it declares the names it lists.
			for _, e := range v.Effects {
				declared[effectKey(e)] = true
			}
			if len(v.Forbids) == 0 {
				return
			}
			owner := typechecker.CallableBindingName(v)
			if owner == "" {
				owner = "a function"
			}
			for _, e := range v.Forbids {
				uses = append(uses, effectUse{name: e, where: owner + " forbids"})
			}
		case *ast.FunctionTypeExpression:
			rows = rows || v.EffectsDeclared
			for _, e := range v.Effects {
				uses = append(uses, effectUse{name: e, where: "the effect row of a function type names"})
			}
		}
	})
	if len(uses) == 0 {
		return nil, rows
	}
	names := make([]string, 0, len(declared))
	for name := range declared {
		names = append(names, name)
	}
	sort.Strings(names)
	reported := map[*ast.EffectName]bool{}
	for _, use := range uses {
		key := effectKey(use.name)
		if declared[key] || reported[use.name] {
			continue
		}
		reported[use.name] = true
		message := fmt.Sprintf("%s %s, which is not a declared effect", use.where, key)
		if near := nearestEffectName(key, names); near != "" {
			message += "; did you mean " + near + "?"
		}
		d := diagnostic.NewDiagnosticFromNodeWithCode(use.name, "compiler", CodeEffectUndeclared, message)
		d.AddNote("an effect is declared when the language or the standard library defines it, or when the effects clause of a function, extern or asm-backed declaration in a package of this build names it (docs/spec/60-effects-allocation.md section 2c)")
		undeclared = append(undeclared, d)
	}
	return undeclared, rows
}

// nearestEffectName returns the declared name a misspelling most likely
// meant, or "": a name that differs in letter case alone, else the closest
// one within two edits (one for a name of at most four characters). Ties
// go to the first in sorted order, so the diagnostic is deterministic.
func nearestEffectName(name string, declared []string) string {
	for _, candidate := range declared {
		if candidate != name && strings.EqualFold(candidate, name) {
			return candidate
		}
	}
	limit := 2
	if len(name) <= 4 {
		limit = 1
	}
	best, bestDistance := "", limit+1
	for _, candidate := range declared {
		if candidate == name {
			continue
		}
		if distance := editDistance(name, candidate, limit); distance < bestDistance {
			best, bestDistance = candidate, distance
		}
	}
	return best
}

// editDistance is the optimal string alignment distance between a and b:
// the number of single-character insertions, deletions, substitutions and
// transpositions of adjacent characters that turn one into the other. It
// returns limit+1 as soon as the distance is known to exceed limit.
func editDistance(a, b string, limit int) int {
	ra, rb := []rune(a), []rune(b)
	if diff := len(ra) - len(rb); diff > limit || -diff > limit {
		return limit + 1
	}
	previous2 := make([]int, len(rb)+1)
	previous := make([]int, len(rb)+1)
	current := make([]int, len(rb)+1)
	for j := range previous {
		previous[j] = j
	}
	for i := 1; i <= len(ra); i++ {
		current[0] = i
		rowMin := current[0]
		for j := 1; j <= len(rb); j++ {
			cost := 1
			if ra[i-1] == rb[j-1] {
				cost = 0
			}
			value := min(previous[j]+1, current[j-1]+1, previous[j-1]+cost)
			if i > 1 && j > 1 && ra[i-1] == rb[j-2] && ra[i-2] == rb[j-1] {
				value = min(value, previous2[j-2]+1)
			}
			current[j] = value
			rowMin = min(rowMin, value)
		}
		if rowMin > limit {
			return limit + 1
		}
		previous2, previous, current = previous, current, previous2
	}
	return min(previous[len(rb)], limit+1)
}
