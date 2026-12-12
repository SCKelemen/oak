// Package zerovalues is the table of storage declared without a value: one
// row for each place such storage is declared and each kind of type it is
// declared at, as a program, beside its twin: the same program with the
// value written out, with the storage declared below its type, or, where
// the type is a sealed import's, with the package imported without a
// signature (TwinKind).
//
// A compiled lane gives storage declared without a value the zero of its
// type: every byte zero (docs/spec/10-syntax.md section 2). The
// interpreter, which a session runs and both provers evaluate a theorem
// with, makes that value from the type (evaluator/zero.go). Where it had
// no zero value for the type it bound the name to the unit value and went
// on, and both provers refuted a theorem the built program satisfies
// (docs/spec/125-verification.md section 4.4). The table is how the two
// were found to differ, and the test beside it holds every row: the
// program that declares the storage without a value is told what its twin
// is told, and gives the twin's value.
package zerovalues

// Group says which part of the table a row belongs to.
type Group int

const (
	// First is the first table: the places storage is declared without a
	// value (a local, a global, a field, an element, a payload, a local of
	// a loop, of a generic function) and the types the review knew.
	First Group = iota
	// Order is storage declared above the declaration of its type, which
	// the checker accepts: it resolves a package's types before it checks
	// an initializer.
	Order
	// Kinds is the kinds of type the first table left out: the types of
	// the c library, every vector of the simd library, the scalable
	// vectors, and the values the compiled lanes refuse and the
	// interpreter carries (docs/spec/20-types.md section 3.2).
	Kinds
	// Sealed is storage of the type of a sealed import, `h.Key` under
	// `h: { Key: type, ... } = import(...)`: a fresh type that has no
	// declaration, whose zero is the zero of the type it seals
	// (docs/spec/83-modules.md section 6.3). Each row is one file, whose
	// packages are nested modules.
	Sealed
)

func (g Group) String() string {
	switch g {
	case Order:
		return "order"
	case Kinds:
		return "kinds"
	case Sealed:
		return "sealed"
	}
	return "first"
}

// TwinKind says how a row's twin differs from it.
type TwinKind int

const (
	// Written is a twin that writes the zero value out.
	Written TwinKind = iota
	// Below is a twin that declares the storage below its type, still
	// without a value.
	Below
	// Plain is a twin that imports the package without a signature, so
	// that the storage, still declared without a value, is of the
	// package's own type. Nothing in the importing package writes a value
	// of a sealed import's type, and the type cannot be declared anywhere
	// else, so a row of such storage has neither of the other twins.
	Plain
)

// Row is one program that declares storage without a value.
type Row struct {
	Name  string
	Group Group
	// Bare is the program, without the theorem and the main every row
	// ends with (Tail). It has `probe: (): u32`, which is 0 where the
	// storage reads as the zero of its type.
	Bare string
	// Twin is the same program with the value written out, or with the
	// storage declared below its type (TwinKind). Empty where nothing
	// writes the value: an empty view has no literal.
	Twin     string
	TwinKind TwinKind
	// Vet is what `oak vet` says of the bare program: empty where it
	// accepts, and otherwise the codes it refuses with. Front is the same
	// for the check `oak prove` and a session make, which is not held to
	// the restrictions of the compiled lanes. The checker is the same
	// before and after the interpreter's repair, so both are the tip's.
	Vet, Front string
	// Waits is empty for all but a few rows. It says what a compiled
	// lane makes of the row's program today that the interpreter's zero
	// value does not decide, and the item of the requests note or the
	// question it waits on. The row holds today's outcome on the checks
	// and in the interpreter; the table builds nothing.
	Waits string
}

// Tail is what every program of the table ends with: the theorem that the
// storage reads as zero, and a main that gives 42 when it does.
const Tail = "\nis_zero: theorem () { probe() == u32(0) }\n\nmain: (): i32 = i32(u8_trunc_u32(probe())) + 42\n"

// Theorem is the name of the theorem of Tail.
const Theorem = "is_zero"

// Rows is the table.
func Rows() []Row { return rows }

// Program is the row's program.
func (r Row) Program() string { return r.Bare + Tail }

// TwinProgram is the program of the row's twin, and false where it has
// none.
func (r Row) TwinProgram() (string, bool) {
	if r.Twin == "" {
		return "", false
	}
	return r.Twin + Tail, true
}
