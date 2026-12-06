# Modules and Packages

Status: normative; implemented (`compiler/modules.go`, `compiler/derive.go`,
`modules/`), Lean model and proofs in `spec/lean/Oak/Modules.lean`. The
bootstrap standard library keeps its prelude-style `import(std)` /
`import(testing)` splice and is importable as qualified views (section 9)
until it is re-cut into packages.

Oak takes the **unit structure of Go** — a package is a directory, a module is
a versioned tree of packages with one manifest, imports are explicit and
acyclic, unused imports are errors — and the **abstraction discipline of ML
module systems** — visibility is declared, types can be exported without their
definitions, and an import can be sealed to a signature that says exactly what
the client may see. **A package is a namespace with a checked interface; a
module is the unit of versioning; neither adds runtime work.**

## 1. Design position

- **Packages, not textual inclusion.** Importing a package brings its exported
  names into scope under a qualifier. Nothing is spliced unqualified into the
  importer (the bootstrap `std` is the one grandfathered exception, section 9).
- **Explicit visibility.** A declaration is private unless marked `pub`. The
  compiler never infers visibility from capitalization or spelling
  (`82-package-semver.md` section 5). This is a language-version decision.
- **Abstract types are ordinary declarations.** `pub(opaque)` exports a type's
  name and hides its definition. There is no separate signature language for
  types: the representation axis stays private by default
  (`45-representations.md` section 8).
- **Signatures are record shapes.** An import may be sealed to a semantic
  record shape whose members are values or abstract types
  (`{ Key: type, hash: (Key) -> u64 }`). One construct — the record shape of
  `40-records.md` — serves as the module interface (one fact, many
  projections).
- **Functors are generic packages, monomorphized at import.**
  `package pair[T, N: u32]` is instantiated by `import("...")[u8, 3]`; each
  argument list is a distinct concrete package (section 6.7). There is no
  runtime module object.
- **Names come from somewhere visible.** Members are qualified
  (`alias.member`) or imported by name (`{ f, g } := import(...)`); there is
  `open import(...)` is available but a name it binds may never be bound by
  anything else, so what an identifier means never depends on precedence.
- **Whole-program, one translation unit.** The compiler resolves every package
  of the build into one flat program before type checking. Encapsulation is a
  static rule enforced by the elaborator, not a link-time property; the C
  backend sees only injectively renamed declarations (section 7).
- **Fail closed everywhere.** An import that cannot be resolved, a member that
  is not exported, a package name that disagrees with its directory, an import
  cycle, a missing module — each is a hard error with a stable code (section
  8). The loader never guesses a directory, a version, or a visibility.
- **No hidden work.** Module loading is a compile-time activity over local
  files. The compiler performs no network access; dependency modules are
  provided through `replace` directives or a module cache directory
  (section 4.3).

## 2. Packages

A **package** is a directory of `.oak` files. Every file begins with a package
clause naming the package:

```oak
package geometry
```

Rules (diagnostic `OAK-M0103`):

- every file of the directory carries the same package name; a file of the
  **root** package (the directory being built) may omit the clause and is then
  `package main` — the single-file rule — while files of imported packages
  must declare it;
- the name is a lowercase ASCII identifier without `__`;
- an importable package is named after the last segment of its import path
  (`example.com/hello/geometry` is `package geometry`) — there is no Go-style
  gap between directory name and package name;
- `package main` cannot be imported; it is the root of an executable build,
  which starts at its function `main` (`90-backend.md` §3a).

A file given to a command by itself is the root package of one file: the
loader that loads a directory loads it, with that file for its sources,
so the file is held to these rules, and to every other rule of this
chapter, as the only file of its directory is (`115-tooling.md` §1). It
is a package of the module its directory stands in, under that module's
manifest (section 4.1); whether the manifest above a file that imports
nothing should judge it is not settled, and it does.

Files are a storage spelling of a package, not a semantic boundary (the
constitution's syntax-equivalence rule applied to file boundaries). All
package-level declarations of all files share one package scope, exported or
not, and imports are package-scoped (section 3.3). `*_test.oak` files belong to
the package only when the build is a test build (`110-testing.md`).

The order of the declarations in a file, and of the files, is no part of
that scope: a function, generic or not and with a constraint or without, a
type and an interface are in scope above their declarations as below them,
and in every file of the package (`20-types.md` §8 and §11.2). A call of a
constrained generic function from above its declaration used to pass
`oak vet` and stop in the C compiler, and an interface was in scope from
its declaration on.

A package declares a type, an interface or a tag schema once. A second
declaration under a name the package has already declared, in the same
file or in another, is `OAK-M0103`, at the second declaration and naming
the file of the first. A file given alone is the root package of one file
and is held to the rule by every command, as the files of a directory and
the inputs of a session are. A value declared again, a function or a
binding, is the type checker's to refuse (`OAK-T1003`), in each of the
three.

A file holds its package clause, its imports (section 3.2), and package-level
declarations: functions and methods, bindings, types, interfaces, tag schemas,
protocols, `literals` and `concurrent` declarations, nested modules (section
3.5), and `static_assert` claims (`40-records.md` §6b), which the compiler
decides and never runs. **Nothing at the top level of a file runs.** A program
starts at `main` (`90-backend.md` §3a), and a top-level binding is static
storage whose initializer is a constant (`60-effects-allocation.md` §10a). A
statement at the top level is therefore a syntax error at its first token
(`OAK-P1007`, `15-diagnostics.md` §2): an assignment, a call or any other
expression, a discard, a block, a loop, a `break`, an `unsafe` block. It is
never accepted and then left out of the program. The body of a nested module
is held to the same rule, and `return` and `defer` outside a function are
syntax errors of their own (`10-syntax.md` §2e, §4b). A REPL session is the
one program in which a statement at the top level runs (section 10).

A package function has one declaration per name, including generic
functions. Its parameter types and return type do not distinguish
declarations. Each receiver type has its own method names. Two receiver
types may both declare `score`, and an independent package function
`score` may coexist with both. An unqualified call uses the package
function, also inside a method of that name: a method is reached through
a receiver and is no binding in its own body, so `score(x)` inside
`fn (s: First) score` is checked and run as the package function, and is an
unbound name when there is none. Section 6.5 and `10-syntax.md` §13 give
the receiver lookup rule.

## 3. Imports

### 3.1 Import paths

An import path is a `/`-separated sequence of segments. Each segment is a
non-empty run of ASCII lowercase letters, digits, `.`, `_`, and `-`, starting
with a letter or digit; `.` and `..` are not segments; no segment contains
`__`; the whole path is at most 256 bytes (`OAK-M0101`).

A path whose first segment contains no dot names a **standard library**
package (`std`, `testing`, `strings`, `json`, `unicode`, ...; section 9). A path whose
first segment contains a dot (`example.com/hello`) belongs to a module (section
4). The grammar is what makes the directory mapping containment-safe: a valid
path can only name a directory below a module root, never `..` out of it.

### 3.2 Import forms

```oak
import("example.com/hello/geometry")            // binds geometry
geo := import("example.com/hello/geometry")     // binds geo
h: { Key: type, hash: (Key) -> u64 } = import("example.com/hello/fnv")  // sealed
import(std)                                     // bootstrap, unqualified (section 9)
```

- The **statement form** binds the last path segment.
- The **binding form** `name := import(path)` chooses the alias.
- The **sealed form** `name: Sig = import(path)` chooses the alias and seals
  the import to the signature `Sig` (section 6.3).
- The **selective form** `{ f, g } := import(path)` binds the named exported
  members unqualified; each name is resolved by the visibility rule of
  section 6 and follows the alias rules (no collision with declarations or
  other imports, unused names are errors). A selective import cannot be
  sealed.
- The **open form** `open import(path)` binds **every** exported member of
  the package unqualified, exactly as a selective import naming them all
  would. The names are those the package exports when it is loaded, so the
  set can grow with the dependency; to keep that growth from silently
  changing meaning, a name an open binds may not also be bound by a
  package-level declaration, an import alias, a selective import, or another
  open (`OAK-M0115`, checked at the importer, never resolved by precedence).
  An open cannot be bound, sealed, or repeated for one package; an open none
  of whose names is used is an unused import. `Oak.Modules.OpenImports`
  states the rule: an open is rejected exactly when an export is already
  bound (`openBind_none_iff`), an accepted open binds exactly the exports
  and none was bound before (`openBind_some`), and adding exports can only
  turn acceptance into rejection, never change a binding
  (`openBind_none_mono`).
- A bare identifier path (`import(std)`) is sugar for a single-segment path.

`import(...)` is legal only as a top-level import statement or as the entire
initializer of a top-level binding; anywhere else it is rejected
(`OAK-M0111`). Imports precede declarations in a file (`OAK-M0111`). One path
per import statement. The placement rule is a file's, whichever import it is
(a bootstrap import of section 9 included) and however the file is given: a
file of a package directory, and a single file that a command is given,
which is the root package of one file (`115-tooling.md` §1). The diagnostic
stands at the import and names the file, the line and the column.

### 3.3 Aliases

An import alias is a **package-scoped name**: every file of the package sees
it, two files may repeat the same import under the same alias, and it is an
error (`OAK-M0107`) when

- two imports bind one alias to different paths, or one path to a sealed and
  an unsealed binding;
- an alias collides with a package-level declaration or with a compiler-known
  library name (`c`, `arm64`, `simd`);
- an alias is used as a value or redeclared anywhere in the package — a
  package is not a value and aliases are never shadowed;
- an import is unused.

An unused import is reported at the import, in a single file as in a
directory (`115-tooling.md` §1). A REPL session alone may import before it
uses (section 10). A bootstrap import (section 9) binds no alias, and no
form reports one whose names are all unused; whether that should be an
unused import is not settled.

### 3.4 Qualified references

A package member is referenced as `alias.member` in expression position and in
type position. All of the following resolve through one rule (section 6):

```oak
geo.make(1, 2)                  // exported function
limit: u32 = geo.MAX_POINTS     // exported constant, read as a value
p: geo.Point = geo.origin()     // exported type
r: ring.Ring[u8, 8]             // exported generic type with arguments
geo.Point { x: 1, y: 2 }        // typed record literal (transparent types only)
s: geo.Shape = .Line(3)         // variant construction with expected type
```

A qualified import binds the alias and **nothing else**. The members of an
imported package are never in scope unqualified — not its exports, not its
private declarations, not the exports of the packages it imports in turn —
whether the package belongs to a module or to the standard library. So an
unqualified identifier in a package means, in this order of *existence* and
never of precedence (Oak has no shadowing): a local binding or parameter, a
declaration of the package itself, a name bound by a selective or open
import, a name of the core prelude when the build splices it (section 9), or
a compiler builtin. It means nothing else. In particular **a package never
names a declaration of the package that imports it**, nor of any package it
does not import: what a package means is the same in every program that
imports it. Consequently:

- a package may declare, or bind locally, a name that an imported package
  also exports; the two never meet, because the import's is spelled
  `alias.name`;
- two imported packages may export the same name;
- a compiler builtin (`min`, `len`, the conversion families, ...) keeps its
  meaning whatever any imported package exports;
- adding an export to a package cannot change the meaning of, or break, a
  program that imports it qualified.

The rule is asked where a declaration stands, and of every function in
the same way. A parameter or a local that repeats a name in scope is
`OAK-T1003` in a function, in a generic function with a constraint or
without one and in a function with an extensible-record parameter, at
package level and in a body, whether or not anything calls the function
(`20-types.md` §11.2). A generic function without a constraint is checked
as its instances and was held to the rule by none of them: its parameter
could repeat a parameter or a local of the function around it, a function
of that body, or a binding or a function of its package.

**A builtin's name is not reserved.** A compiler builtin is named in call
position: `len(v)`, `assert(ok)`, `u8_trunc_u32(x)`,
`atomic_load_relaxed(p)`. The order above makes a declaration of that name
the meaning of the call:

- a function a package declares under a builtin's name is the function a
  call of that name means everywhere in the package, and the builtin is not
  reachable there. With `assert: (a: u32, b: u32): u32` declared,
  `assert(1, 2)` calls it and `assert(ok)` is a wrong call of it
  (`OAK-T1201`). An extern binding is such a function, and so is a function
  an asm unit realizes. An importer spells the function `alias.assert`, as
  it spells every member;
- a top-level binding, a parameter or a local **of function type** is
  called by its name like a function, and is what a call of the name means
  in its scope: in `apply: (len: (u32) -> u32, x: u32): u32 = len(x)` the
  call is of the parameter. So is the binder of an arm whose payload is a
  function, and it makes no difference how the type was found: after
  `len := other`, with `other` a function, `len(a)` calls `other`;
- a binding that holds no function is never called, so it does not take
  the call: after `len: u32 = len(v)`, `len(w)` is still the builtin and
  `len` alone is the binding. The floating-point intrinsics differ, by
  `20-types.md` §11.3.5: any binding of the name takes it, and `min(a, b)`
  under `min: f64` is a call of a value that is not a function
  (`OAK-T1202`). The binding takes the name in its scope and nowhere
  else (`10-syntax.md` §3): a function declared in a body above a `min`
  of that body calls the intrinsic. Each stage that knows the intrinsics
  asks its own scope for a binding, and the interpreter asks the scope a
  call runs in, which holds what the body declares below the function
  the call stands in. So a function declared in a body under an
  intrinsic's name, and a local or the binder of an arm that holds a
  function, take the internal name `0fn_<name>` from the declaration on,
  as under any other builtin's name (below): above the declaration no
  stage finds a binding of the spelling. A function of the package keeps
  the name;
- a field, a method, a variant, and a record or sum type are not called by
  their bare names and take a builtin's name freely;
- a layout query is written with a type argument (`size_of[T]()`,
  `offset_of[T](field)`), which a call of a function is not, so a function
  `offset_of` with a body and the query each keep their form. An extern
  binding or a binding of function type spelled like a query takes the
  name, as for any other builtin;
- the names of the primitive types (`u8` … `i64`, `u128`, `f32`, `f64`,
  the storage formats, `int`, `uint`, `ptr`, `uptr`, `byte`, `rune`,
  `string`) are types in scope in every package, and `u8(x)` constructs
  one. A function may not take such a name: the declaration is `OAK-T1003`,
  in any package;
- a refinement is constructed by a call of its name as well, `Small(v)`
  (`20-types.md` §12), wherever the type is in scope. A function declared
  in a body hides a function of the package with its name and nothing
  else (`10-syntax.md` §3), so one under the name of a refinement is
  `OAK-T1003`: it was accepted and never called, since the construction is
  read before any scope is asked.

The type checker types a call whose callee is spelled like a builtin by
the builtin's rule before it asks any scope for the name; only the
construction of a refinement is read before that. So the elaborator gives
a function of the root package that is spelled like a builtin, and a
binding of function type in any package, the internal name `0fn_<name>`
(section 7) in its declaration and at every use, the way it gives every
other package's members theirs.
A function declared inside a body is called by its name as well, so it
takes the name the same way, in any package, from its declaration to the
end of its block, which is where it is in scope (`10-syntax.md` §3): `len`
declared in a body is what `len(a)` calls there, where it used to be
declared and never called, and before the declaration and after the block
`len` is the builtin. A layout query's name is taken for
it whether or not the function has a body. A function declared in a body
under the name of a primitive type is `OAK-T1003`, as one of a package is.
The elaborator reads the syntax, so it knows a binding that writes a
function type or is initialized with a literal. A local whose type is
inferred and the binder of an arm are functions only to the checker,
which gives the binder the internal name where it learns the type, and
with it every use of the name in the binder's scope, before it reads that
scope: the statements after the local in its block, and the body of the
arm. A function of the root with a body that is spelled like a layout
query takes the internal name as well, in its declaration and at every
use but one: the callee of a query, the name before a type argument in
`size_of[T]()`, keeps its spelling. Every stage then has a function where
the program calls one and a query where it asks one.
A diagnostic, the C symbol (`90-backend.md`, "C identifier mangling"), an
API snapshot and the Lean extraction name the function as the program
does.

**A value named like a primitive type.** The internal name does not reach
the names of the primitive types: a function may not take one, and a
value may. `uint := fn(x: u32): u32 = x + 37` is accepted, and so are a
parameter `int: (i32) -> i32` and the binder of an arm that holds a
function. Two bullets above then speak of `uint(5)` in the value's scope:
a binding of function type is what a call of its name means, and the name
of a primitive type is a type in every scope, which the call constructs.
Which holds is **not settled**. The checker reads the construction: it
asks the forms of a builtin's name before it asks any scope, and writes
what it read on the call (`ast.CallBinding`). The interpreter, which
`oak prove` and a session run, evaluates the conversion as well, and the
C backend takes what a call is a call of from the checker's binding
(`90-backend.md` §5b). It read the callee's spelling, had no conversion
of the four names whose width is the target's, and wrote the name for
the C compiler to look up, so the built program called the value, and it
alone. For `int`, `uint`, `ptr` and `uptr` the compiled lanes have no
lowering of the builtin, and refuse the call the checker types as one
(`OAK-T1105`), with or without a binding of the name; a command that
generates no code runs it. Under every other primitive type's name the
built program has the checker's value: `u8(x)` beside a local `u8` that
holds a function is the conversion on every lane. `string` is the one
name of which the interpreter has no builtin. Today it stops at
`string(s)`, with a value of that name in scope or without one, where the
checker reads the constructor and the compiled lanes refuse the call;
until it read the checker's binding it evaluated the callee as a name of
the scope, and beside a value that holds a function it called the value.
This paragraph says what the stages do, and is no rule: what the four
machine-sized constructors and `string(s)` are to do on a lane is open
(`docs/notes/v1-roadmap-2026-11.md` section 6, Q4), and so is which of
the two bullets holds beside a value of the name.

A type, unlike a function or a value, takes the call: a refinement
declared under the name of a primitive type is what a call of the name
constructs, and the name is the builtin where a type is written
(`20-types.md` §12). A type parameter takes both: in `same[u8]: (x: u8):
u8 = u8(x)` the name is the parameter, which is its argument at each
instance, in the annotations and in the call.

**A call the compiler writes is the builtin's.** A derived body, a codec,
the projections of a protocol and the functions of a literal set are text
the compiler writes into the package that asked for it (section 6.6,
`112-protocols.md` §2), and a callee in that text is a spelling like any
other. Where the text calls a builtin, `u8(0)` for the zero of a reserved
field, `u32(n)` for a typed constant, `len`, `assert`, a named conversion,
the call is the builtin's whatever the program declares under the name:
the generator says on the call what it wrote, and the checker does not ask
of such a call whether it constructs a refinement of the program, which is
the one declaration that answers for a builtin's name before the builtin
does. So `derive.reserved_zero` over a field `reserved: u8` is the same
function with and without `u8: type = u16 where value > 5` beside it. The
kernel of a literal set is held to the same: it is the library's text, and
it is the compiler that puts it into a program, which imports nothing for
it. A floating-point intrinsic and a layout query cannot be written so,
because each steps aside for a declaration of the program by design, and
no generator calls one. The theorem decider of the default `oak prove`
follows the checker here, as `oak prove --solver go` does: a call the
checker bound to the builtin is the builtin's, whatever the program
declares under the name (`asm/verify.go` `guardOf`; the `prove` lanes of
the two D77 cases).

What a call that the program writes means is not changed by this: beside
`u32: type = u8 where value > 5` the program's own `u32(1)` constructs the
refinement, also where the program wrote it in a guard or an effect that
a projection carries. Nor is the text of a package the program imports
the compiler's in this sense. What a declaration of the program under a
builtin's name does to an imported package's own calls, and whether a
declaration may take such a name at all, is road map decision Q74.

**Every stage reads the binding.** What a call is a call of is decided
once, by the type checker, which has the scope the call is written in,
and is written on the call (`ast.CallBinding`: a builtin, a function of
the package, a value in scope, the function's own call, the construction
of a refinement, a member of a compiler-known library; a method by the
name the checker resolved). No stage behind the checker decides it again
from the callee's spelling, or from a scope of its own: the C backend,
the Lean extraction and the Metal emitter (`90-backend.md` §5b), the
borrow checker, the discipline analysis, the effect analysis, the claims
and the layout checks, the lowering, the host form of a kernel, the
interpreter, and the statements a session writes for Lean. Each has the
functions that say what a call is in a file of its own (`callee.go`), and
a test that holds its sources to them.

The renaming above does not make that redundant, because a type keeps its
name. A refinement may be declared under any builtin's name, `view: type
= u16 where value > 5`, and `view(x)` is then its construction. The
stages that compared spellings each had a program of their own: the
borrow checker refused that construction by the builtin's rule ("view()
argument x must be &owner of an owned array"), and one under `str_bytes`
as a string view of no tracked source, in programs that every lane builds
under any other name. Nor does a scope of a stage's own agree with the
checker's by itself: the interpreter asked the scope a call runs in
whether a library's name is bound, which holds what the body around a
function declares below it (`92-ffi.md` §2); the effect analysis found
the binder of an arm under the name of a function of the package and
held a call through the binder to that function's rows
(`60-effects-allocation.md` §2a), and charged the conversion `u8(a)`
beside a value named `u8` that holds a function as a call through the
value.

Two kinds of call carry no binding, and are read by their spelling,
which is all there is of them: a call in a tree no checker has typed yet,
which the passes before the checker read (the loader, the lowerings of
the derived forms, the source inliner; what the inliner expands is then
held to the binding of a check of the source); and a call in the arm of a
match that an instance of a generic function excludes, which no checker
types and nothing runs (`35-pattern-analysis.md` §7.1). A call a pass
writes behind the checker carries a binding like any other: the rewrite
of an operator writes the call of the function the checker resolved the
operator to, with that function's binding (`10-syntax.md` §14).

**The record is of the callee the stages read.** The checker respells
the callee of a call of a generic function to the instance the call makes
(`20-types.md` §11.2), and the record of the call is the instance's: a
declaration of the package where the instance is a function of the
program, the function's own call inside the instance, and a value in
scope where the template reads the body it is declared in, since its
instance is then a function of that body. The call of a function without
a constraint is typed again under the instance's name, which makes the
record. The call of a constrained function is typed under the name the
program wrote, where its contract is checked, and respelled afterwards,
and it kept the record of that name: the instance of a constrained
function declared inside a body was called as a value in scope, by the
function around it and by itself, where it is a function of the program.
Every stage that asks the record read it so. A call of the instance to
itself in tail position was no loop, and a tail cycle of equal signatures
through it no trampoline: the program was accepted with a record
(`OAK-D0102`) and a deep recursion ended it on a signal at `--opt 0`,
where the same function without the constraint, or at the package, is a
loop (`85-discipline.md` §2). A call that only reads an array of the
package was refused while the array is lent (`OAK-B0103`), and a view the
instance returns from the view it is handed had no owner (`OAK-B0109`;
`50-borrowing.md` §2).

**A name that only the importing package declares is unbound.** The
members of the build's root keep the names the program gave them in the
flat program every later stage reads (section 7), and no other package may
meet them there. A function, a generic function, a binding, a type, an
interface, a record shape, a tag schema, a theorem or a foreign function
that the root declares, and a package names without declaring or importing
it, is what the same name is where nobody declares it: `OAK-T1001` where a
value or a callee is named, `OAK-T1002` where a type is, `OAK-T0101` in a
constraint, and each at the name, in the package's file, under the
spelling the source has. The position does not matter (a callee, a value,
an assignment, a borrow, a static initializer, a type, a field's type, a
type argument, a layout query, a pattern, a constraint, a field's tag),
nor where the name stands (a body, a generic function, a function declared
in a body, a theorem). The same holds for the declarations a `*_test.oak`
file gives the root in a test build (section 2), for a nested module of the
root, which is a package like any other (section 3.5), for an instance of a
generic package, whose arguments name what the importer named and whose
own text names nothing of the importer, and for a standard library
package. What a package binds itself under such a spelling is its own: a
parameter, a local, a type parameter, a pattern's binder or a function
declared in a body may be spelled like a member of the root, as section 7
says of any local. Where the root holds a binding that is no function
under the name of a builtin (below), a call of the name in another package
is the builtin's, and the name read as a value there is unbound. A
function or a binding of the root that is spelled like a floating-point
intrinsic (`abs`, `min`, `floor`, ...) takes the intrinsic's name in the
root, as the rule below says, and in no other package: `abs(x)` in an
imported package, the standard library's `math` among them, is the
intrinsic, or a binding of that package. The same holds for a binding of
the root spelled like a compiler-known library: `c.Int(x)` in an imported
package is the library's. It holds for the spliced bootstrap library too
(section 9), which is a package of its own beside the root: under a
program's `is_nan`, of whatever form, the testing library's `is_nan(a)` is
the intrinsic, and under a program's `c` its `c.UInt32(id)` is the
library's. The program's declaration is the program's alone; it is never
refused for what the library wrote, nor in the library's file.

**A declaration of the root under a name the language means.** A
builtin's name is not reserved (above), so the root may declare a type
under the name of a builtin type, of a builtin that is called or of a
layout query, and a value under a builtin type's name. Whether a
declaration may take a builtin type's name at all is road map decision
Q74, and this paragraph settles nothing of it. Every text of the
program but the root's writes
such a name for the language's: in a package, a nested module, an
instance of a generic package and the standard library, `u8(x)` is the
constructor, `u8_trunc_u32(x)` the conversion and `len(v)` the builtin,
whatever the root declares; and `u8 { v: true }`, `u8.Left(42)`,
`u8.u8(300)`, `u8[u16]` and `u8` read as a value name nothing there, as
where no package declares the name (`OAK-T1002`, `OAK-T1001`,
`OAK-T1004`). The type checker asks three things of the whole program by
the spelling alone: whether a callee names a refinement, which it asks
before any builtin form; what type a record literal, a variant, a
pattern or an application names; and what value a name is. Under its own
name the root's declaration answered each of them from every text. A
refinement of the root under `u8_trunc_u32` took a package's conversion,
which then converted nothing: 298 came out as 298, in a function that
gives 42 in every other program. One under `u8` took `u8(7)` in every
package and in the library: the program stopped at the root's guard, or
the library's own text was refused. A record of the root under `u8` was
what `u8 { v: true }` made in a package, a binding of the root under
`u8` what `u8 + 35` read there, and a parameter `u8: u32` of a package
was a second declaration of the root's record (`OAK-T1003`).

So the root gives the name up. The declaration takes the internal name
`0own_<name>` (section 7), and so does every identifier of the root's
own text that means the declaration: the flat program then holds no
declaration under the builtin's spelling. What the root's own text means
by the name is what one file means (`20-types.md` §11.0c). Where a type
stands, in the bracket of a layout query or of `view_as` and `span_as`,
and as the type argument of a generic function, a builtin type's name is
the builtin type; the name of a builtin that is called is no type of the
language, and is the declaration there (`size_of[len]()` beside a type
`len` of the root asks the size of that type). A query and a cast are
calls, `size_of[T]()` and `view_as[U](v)`: the name before the bracket of
the call is the query's and the cast's whatever the root declares under
it, and the same spelling without a call is an index expression like any
other, the subscript of a value and the application of a type
(`size_of[u8]` beside a value `size_of` and a binding `u8` of the root
reads the binding). The bracket of `c.own`, `c.borrow` and `c.borrow_mut`
holds the element's type (`92-ffi.md` §2.7), and there too the name is
the builtin type: `c.own[u8](p, n)` beside a record `u8` of the root owns
a buffer of bytes. Called, it is the
declaration where that is a refinement, whose
construction a call is, and the builtin's beside any other declaration.
A refinement written over its own name, `u8: type = u8 where value >=
u8(1)`, is refused where it stands (`OAK-T0902`) and constructs nothing:
a call of the name beside it is the builtin's.
The name of a record literal, of a variant's type and of a pattern's
type, the base of an application, a subscript and the name read as a
value are the declaration. A type parameter under the name is the
parameter in every use inside the declaration that has it
(`20-types.md` §11.0b), a callee, a value and the name of a record
literal among them, and none of those names the root's declaration: in
`g[len]: (x: len): u32 { len(xs) }` beside a record `len` of the root,
the instance at `u16` calls `u16`. The declaration's own name is the
declaration, whatever its parameters are called: in
`u8[u8, B]: type = | Hold: u8 | Other: B` the first `u8` is the type the
root declares and every other the parameter. A binder of the root's own
text under
the name is what it was: refused beside a record, a refinement or a
binding of the name, and the binding of its scope beside any other. A
diagnostic, the emitted C, an API snapshot and the Lean extraction name
the declaration as the program does.

An identifier that is a label and no name in scope keeps the spelling
the program wrote, beside every declaration of the root that stands
under an internal name: one that gave its name up, and a function, a
binder that holds a function or a function declared in a body under a
builtin's name (above). Such are the field an `offset_of` query names,
and the names a protocol gives its own vocabulary, a transition with the
step of a fairness assumption, a state, a fact and its markers
(`112-protocols.md` §1): `offset_of[Rec](u8)` beside `u8: u32 = 7` asks
the offset of the field `u8` of `Rec`, and `u8(to: u16): Idle -> Idle`
is the step `U8` of its protocol, as each is beside
`len: (x: u32): u32` where it is spelled `len`. The query is the name
before one bracket; after two the call is a call of an element, and its
argument is a value (`offset_of[0][0](u8)`, of a local `offset_of` that
has elements, passes the binding). The custody state of an owned buffer,
`S` in `Buffer[T, S]`, is a marker of another kind: the checker looks it
up among the declarations in scope and refuses a state that names a
record or a refinement (`92-ffi.md` §2.8.5). It keeps its spelling as
a label does, and the look-up asks for the root's declaration of the
spelling under its internal name as well, under a builtin type's name
too, where the state stands as an argument of a type application:
`Buffer[f32, u8]` beside a record `u8` of the root is refused for the
state.

A generic refinement (`20-types.md` §12.1) is found by the spelling of
its applications before any call is read, and that pass reads the
bracket: integer literals name an instance of the refinement, a name is
left to the checker, and any other expression is refused as an argument
of the refinement (`OAK-T0602`) and then left. Beside a generic
refinement of the root under a cast's or a layout query's name
(`view_as`, `span_as`, `size_of`, `align_of`, `offset_of`), the callee
of a called `view_as[...]` in the root's own text keeps the cast's
spelling,
and the pass finds the root's refinement under the name the program
wrote: `view_as[50](42)` constructs the refinement, `view_as[u16](v)` is
the cast, and `view_as[25 + 25](42)` is refused as the refinement's and
then as the cast's, as each was when the declaration stood under its
name. A package that declares nothing under the name writes the
language's: `size_of[50](x)` in a package beside the root's
`size_of[N: u32]: type = u32 where value < N` is the package's own
query, refused as it is in the package's one file, where it constructed
the root's refinement while the root kept a type's spelling under a
layout query's name. A call after a dot of a layout query's name,
`xs.size_of()`, is the plain call of the name, which no query is, and
names the root's declaration. The pass asks that for the text of the
package that gave the name up and for those five names alone: it takes
`[4]u8` for an application of
`u8`, and beside a generic refinement of the root under `u8` the arrays
of every other text are arrays of the builtin type. So are the root's
own, and the bare name where a type stands (`20-types.md` §11.0c): while
the declaration stood under `u8`, `x: u8 = 7` was refused in the root's
own text (`OAK-T0602`) and `xs: [4]u8` was the application `u8[4]`, an
instance of the program's refinement and no array.

A name the compiler makes from a declaration's name is made from the
name the program gave: the symbol of an instance of a generic type or
function, of its declaration and of each argument (`20-types.md` §11.2),
a derived helper's (section 6.6) and a codec's (`71-codecs.md`), a
method's (`90-backend.md` §13), and the path of an instance of a generic
package (section 6.7). Beside a record of the root under `len`,
`Pair[len]` is `Pair_len` in the emitted C, in the header and in the Lean
extraction, as it was before the root gave the name up, and a
declaration `Pair_len` of the program owns that spelling as it did. One instance has no such spelling: an argument that is a type
of the root under a builtin type's name. `Pair[u8]` is `Pair_u8`, and
that is the instance at the builtin type in every program, since a
builtin type's name written where a type stands is the builtin type. The
root's type is an argument only where the argument is inferred, as in
`wrap(u8(257))` beside `wrap[T]: (x: T): Pair[T]`; that instance is
another than the one at the builtin type, and takes the generated
spelling with the argument written as no program writes a type,
`__oak_spec__Pair__root_du8__`, which a message spells `Pair[root.u8]`.
Where a type's name is data of the program, the text a derived formatter
writes (section 6.6), it is the name the program gave too.

Two kinds of name are not given up, because the checker asks its scope
what a call of one means and the syntax does not say what the answer is
beside a type: a floating-point intrinsic's and a compiler-known
library's. A refinement or a record of the root under `abs` still takes
a package's `abs(x)`, and a type of the root under `c` is still read in
the library's text, which binds `c`: each is refused in the other
text's file. A type declared inside a body is no declaration of the
package and keeps its name (`90-backend.md` §5b). A package that is not
the root holds its own declaration of such a name under the package's
internal name, and what its own text means by the name is what one file
means, by the reading the root's own text is read with (section 7;
requests note, D103).

A variant named by its label alone, where no type is expected, names a
variant of a sum type of the package that writes it, or of the prelude
(`30-adts-patterns.md` §2): never of the importing package's, and never of
a sum type another package keeps private. A sum type of another package is
reached through the import, as `alias.Type.Variant` or through the type
its position expects. Uniform call syntax follows the same rule for the
label after the dot (`10-syntax.md` §13).

An unqualified use of a name that only an imported package declares is
rejected with `OAK-M0117`, which names the package and the spelling to
write (`range_fits` → `bytes.range_fits`, or `b.range_fits` under the alias
`b`), whether or not the root declares a name of that spelling too. When
the name is exported only by a standard library package the package does
not import, the unbound-name diagnostic names the import to add. The
diagnostic is advice about an unbound name, never a resolution: it is
produced only where the name has no meaning.

`alias.Type.Variant(payload)` and `alias.Type.Variant` construct variants of
an imported ADT exactly like the unqualified `Type.Variant(payload)` form:
after elaboration a pass rewrites both into variant expressions
(`compiler/variants.go`), so the checker, lowering, and backend see one
construction form.

**A value under the name of a type.** The checker keeps the names of sum
types, of generic types and of types that are another type apart from
the bindings of values, so a parameter, a local or the binder of a
pattern may be spelled like one, and like a type that a selective or an
open import binds; a parameter and a local may be spelled like a type of
the standard library too, and the binder of a pattern may not, since a
capitalized name in a pattern is a variant. A record type, a composition
and a refinement bind their names where values are bound: a parameter or
a local of such a name is `OAK-T1003`, and the binder of a pattern is
accepted. A binding of the package may not carry the name of any of them
(`OAK-M0103`, `OAK-M0107`, `OAK-M0115`, `OAK-T1003`). Under
`bytes: type = i64`, in

```oak
first: (bytes: []u8, i: u32): u8 = bytes[i]
```

the name before the bracket is the parameter and the expression an
element of it, for the checker and on every lane. What the name means is
**not settled**, and this paragraph says what the stages do: brackets
and the bare name read the value; a dot after the name of a sum type, a
generic type or a type that is another type reads the type, so the field
of a record under such a name is a variant the type does not have
(`OAK-T1401`), for a parameter and for the binder of a pattern; a dot
after the binder of a pattern under the name of a record type or of a
composition reads the field; and a type position reads the type of the
value (`90-backend.md` §5b).

**An index expression is what the checker read.** An element of a value,
`text[i]`, a field of a value, `p.x`, and a variant of a type,
`Shape.Dot`, are one node of the tree, and the type checker is the stage
that tells them apart: it has the scope and the declared types. It
writes what it read on the expression (`ast.IndexReading`), and the
interpreter, which `oak prove` and a session run, reads that record and
no table of names (`evaluator/index_reading.go`). It asked its own table
of declared types, and before the scope: a name the table holds, with a
name after the dot or in the brackets, was a variant of the type. So
`bytes[i]` above was a value of the type `bytes` with the variant `i`.
Compared for equality or matched against a pattern with a wildcard, that
value stopped nothing: `oak prove` refuted a theorem the built program
satisfies, in both modes, and a session printed another value than the
program gives. Anywhere else the evaluation stopped on it, a session
showed the error, and the provers decided by a rung that does not
evaluate or left the theorem open. The same held of a field read with a
dot from the binder of a pattern under the name of a record type or of a
composition, which the table holds as well; of the indexes the host form
of a kernel writes (`56-kernels.md` §2a), `oak_priv_<name>[oak_lane]`,
`oak_sh<n>[oak_lane]` and an array of the kernel read by `lane(G)`, under
a type of the program with the array's name; and, by a spelling of its
own, of a name in brackets spelled `raw`, which was read as the accessor
of a sum value that only a tree no checker read may hold. No compiled
lane was wrong: the lowering and the C backend take an index by its dot
or its brackets, and the native lane gave the built program's value
wherever the interpreter gave another.

An expression that carries no reading is read by its syntax, by the rule
the checker applies: a variant only where a dot is written after the
name of a declared type that is no record type, and a name in brackets
after a value that has elements is an expression. Such an expression is
evaluated as an index in two places: in a tree no checker read, and in
the host form of a kernel, which the interpreter writes after the checker
has run. A checked program holds three more without a reading, each
typed by another rule and evaluated by it: the callee of a call, the
target of a store, and what a template declares, which only its instances
run.

### 3.5 Nested modules

A file may declare a package inside itself:

```oak
package geometry

module units {
  pub scale: (v: i32): i32 = v * 2
}

pub(opaque) Point: type = struct { x: i32, y: i32 }
pub doubled: (p: Point): i32 = units.scale(p.x + p.y)
```

`module name { declarations }` declares the package `<enclosing path>/name`
— here `example.com/hello/geometry/units` — with the block's statements as
its single file. A nested module is a package in every respect: it has its
own `pub` boundary (the enclosing package sees only its exported members,
and `pub(opaque)` hides definitions from it as from anyone), its own
internal names, and an ordinary place in the import graph. The enclosing
package binds `name` as if it had written `name := import("<path>/name")`
(the binding is never reported unused), and any other package imports the
module by its path. The block may itself import packages and declare
modules; importing the enclosing package from inside is a cycle
(`OAK-M0104`). The name follows the package-name grammar and may not be
reserved; declaring one name twice in a package, or alongside a
subdirectory of the same name, is rejected (`OAK-M0116`). The reserved
names are those of the compiler-known libraries, `c`, `arm64` and `simd`,
and `derive`: `name.member` names a member of the library in every
package, so a module may not bind one, as an alias may not (section 3.3).
The refusal is the module's, at its name; it was that of the import the
loader writes for a nested module (`OAK-M0107`, `import alias "arm64" is a
compiler-known library name`), about an alias the program did not write.
A name that ends in a native ABI suffix is `OAK-M0108` (section 7), for
a module as for any identifier. A name that holds `__` is no package
name, and the module is refused for that (`OAK-M0116`), in a directory
and in a file given alone, which is loaded as its directory is; such a
file said `OAK-M0108` of it while it compiled without the loader, which
read the spelling before anything read the module. `module` is a
contextual word: outside this form it is an ordinary identifier. A nested
module belongs to its parent's module and so inherits its discipline
profile and version: under longest-prefix module resolution the nested path
resolves as the parent's unless a module's path is exactly the nested path,
the directory conflict `OAK-M0116` rejects
(`Oak.Modules.NestedPaths.moduleOf_nested`).

A file given alone declares nested modules as a file of a directory does:
it is the root package of one file (section 2), and its modules are the
packages `main/name` outside a module and `<the directory's path>/name`
in one. Such a file was refused for its first module, with the fallback
code and the name of a type of the compiler, unless it also imported a
package by path.

Nested modules are for a package that wants an internal abstraction
boundary without a directory; the directory rule of section 2 is unchanged.
A module snapshot (`82-package-semver.md` section 6) covers nested modules
as packages under their own paths, spelled exactly as a directory package
would spell itself, so publishing and the exact-bump rule see them; a
single-package snapshot (`oak mod api --package`) of a package that declares
nested modules still refuses rather than emit an incomplete claim.

## 4. Modules

### 4.1 The manifest

A **module** is a directory tree rooted at a file named `oak.mod`. Its module
path is the import-path prefix of every package in the tree: the package in
directory `<root>/a/b` has import path `<module path>/a/b`.

```text
module example.com/hello
oak 0.1.0
require example.com/dep 1.2.0
replace example.com/dep => ../dep
// comments start with //
```

- `module <path>` — required, exactly once; the path must have a dotted first
  segment (standard library paths are reserved).
- `oak <version>` — the language version the module is written for
  (informational in v1).
- `require <path> <version>` — a dependency module at a minimum version;
  SemVer with the lexical grammar of `82-package-semver.md` section 3.
- `replace <path> => <dir>` — provide a required module from a local
  directory, relative to the manifest's directory unless absolute. Only the
  A target that is a bare standard library package name (`replace io =>
  iosim`) selects that library as the realization of the port path `io`,
  needs no `require`, and loads the library under the port's path so its
  names qualify as `io.` (`120-io.md` §1).
  root module's replace directives apply.
- `profile <default|strict>` — at most once; the discipline profile every
  package of this module is judged under (`85-discipline.md` section 1). A
  module that declares none is judged under `default`. The command-line
  `--profile` flag overrides the declaration for the root module only.
- `steady <package-path> <function>` — a steady-state entry point
  (`85-discipline.md` section 4): a function of a package of this module
  after which the program may not allocate. The compiler checks it as if it
  declared `forbids { Memory.Allocate }`. Only the root module's `steady`
  lines apply; the package must belong to this module and the function must
  exist, or the manifest fails (`OAK-M0112`). Repeatable; duplicates fail.
- `admit <diagnostic-code>` — a recorded assumption this module accepts
  under the strict profile (`85-discipline.md` section 7): the assumption
  stays recorded and audited but does not reject this module's packages.
  Admissible codes: `OAK-B0110`, `OAK-B0122`, `OAK-B0123`, `OAK-D0102`,
  `OAK-D0103`.
  Only recorded-assumption codes are admissible (`OAK-B0110`, `OAK-D0102`,
  `OAK-D0103`); an error code or any other warning fails the manifest
  (`OAK-M0112`). Admissions apply to the packages of the module whose
  manifest declares them, never to a dependency's or the root's. Repeatable;
  duplicates fail.
- `link <path>` — a native input this module links (section 4.6): a static
  archive (`.a`) or relocatable object (`.o`) named by a slash-separated path
  relative to the module root. Repeatable; duplicates fail.
- `framework <Name>` — a macOS framework this module links (section 4.6).
  Repeatable; duplicates fail.

Unknown directives, duplicates, malformed lines, replaces without a matching
require, and manifests over 1 MiB fail closed (`OAK-M0112`).

A package outside any module (no `oak.mod` above it) may import only the
bootstrap standard library; every other import is unresolvable (`OAK-M0102`).

### 4.2 Version selection

The build collects the `require` lines of the root manifest and of every
manifest it reaches. For each module path the selected version is the
**maximum version any manifest requires** — minimal version selection: the
least version satisfying every requirement (`Oak.Modules.Versions`:
`select_satisfies`, `select_minimal`, `select_mem`). Selection is a function of
the manifests alone; there is no lock file and no network. A dependency
manifest that disagrees with the path it was required under fails closed.

### 4.3 Locating modules

A required module at its selected version is located, in order, through the
root manifest's `replace` directive, else in the module cache directory
(`$OAKMODCACHE`, or `Compilation.WithModuleCache`) at
`<cache>/<path>@v<version>/`. Both must contain the module's `oak.mod`. No
other source exists in v1; fetching into the cache is external tooling
(`OAK-M0112` when absent).

A **vendored** copy takes precedence over both: when `<root>/vendor/<module
path>/oak.mod` exists (written by `oak mod vendor`, `115-tooling.md`), the
loader locates the module there and consults neither `replace` nor the
cache, so a vendored tree builds with no cache at all.

### 4.4 Fetching pinned dependencies

A `require` line may pin the archive that provides the module:

```text
require example.com/dep 1.2.0 https://example.com/dep-1.2.0.tar.gz sha256:<64 hex digits>
```

`oak mod download [dir]` populates the module cache from such lines. The
compiler never fetches. The tool downloads over HTTPS only (redirects may not
leave HTTPS; locations carry no credentials), bounds the archive at 256 MiB,
computes the SHA-256 of the whole archive and compares it with the pinned
digest **before** extracting anything, extracts the gzip-compressed tar into
a staging directory admitting only regular files and directories (no
symlinks, hard links, or devices; no absolute or `..` paths; at most 100 000
members and 1 GiB decompressed), verifies that the extracted `oak.mod`
declares the required module path, checks an archive-carried `api.json`
against the API the extracted source actually exposes at the required
version (`82-package-semver.md` section 7), and only then renames the staging
directory into `<cache>/<path>@v<version>`, beside a download record
(`.oakdigest`: the verified archive digest and a hash over the extracted
files) that `oak mod verify` later checks the entry against. A single
top-level wrapper directory carrying the manifest is stripped. `oak mod pack` produces such an
archive from a module directory, with `api.json` inside and the matching
`require` line printed (`82-package-semver.md` section 7). Identity is the module path, the
URL is a location hint, the digest is the trust anchor: the manifests alone
reproduce a build, as with Zig's pinned dependencies, without Go's proxy
protocol or version-control execution.

An import path is mapped to a directory by the longest module path that is a
segment-wise prefix of it. The resulting directory must exist, contain at least
one `.oak` file, and lie within the module root after symlink resolution;
otherwise the import is unresolvable (`OAK-M0102`).

### 4.5 Tidying the manifest

`oak mod tidy [-w] [dir]` reconciles the `require` directives with what the
module's packages import. The check is syntactic — every `.oak` file of every
package, test files included, is parsed and its import statements collected
(nested module bodies too), never built — so it works on a module that does
not yet compile. An import outside the module and the standard library is
attributed to the `require` whose module path is its longest prefix; a
`require` no import is attributed to is **unused**; an import no `require`
covers is **missing** when the module cache (`$OAKMODCACHE`, section 4.3)
holds a module whose path is its prefix — the highest cached version is
proposed — and **uncovered** otherwise, since the providing module cannot be
inferred offline and the compiler never asks a registry. With `-w` the
manifest is rewritten: unused `require` lines are dropped and missing
modules are appended as `require path version`; every other line —
comments, `replace`, `profile`, `steady`, ordering — is kept verbatim, the
result must parse, and the file is replaced through a temporary file in the
same directory. Uncovered imports are reported for the author.

### 4.6 Native inputs

A module whose packages bind extern functions (`92-ffi.md` section 2.3)
against code the C library does not provide names that code in its
manifest, and every build of the module links it:

```text
module example.com/ml
link runtime/libmlrt.a
link runtime/kernels.o
framework Metal
```

- `link <path>` names a static archive (`.a`) or a relocatable object (`.o`).
  The path is slash-separated and relative to the declaring module's root;
  it may not be absolute and may not contain an empty, `.`, or `..` segment
  (`OAK-M0112` at the manifest). The loader resolves it against the module
  root, requires a regular file, and requires the resolved file to lie inside
  the root through symlinks — the containment rule import paths obey
  (section 4.3) — or the build fails with `OAK-M0112` naming the directive
  and operand. Shared libraries, linker scripts, and bare flags are not
  accepted: a `link` operand is a file, never an option.
- `framework <Name>` names a macOS framework (`Metal`, `Foundation`); the
  name is an identifier. On macOS it becomes `-framework Name`; on every
  other host it is skipped and the build notes the skip once. It is not an
  error to declare a framework on a host without them, so one manifest
  serves both.

`oak build`, `oak run`, `oak install`, and `oak test` pass the inputs to the
C compiler after the emitted C (and the asm companion object), as argument
vector entries — never through a shell — in **link order**: the root module's
lines in declaration order, objects before frameworks, then each dependency
module that contributes a loaded package, by module path. A module links
what its own manifest declares; a dependency's `link` and `framework` lines
take effect when the root reaches one of its packages, the way its `admit`
lines scope to its own packages. The bytes of every linked object and the
name of every framework are part of the executable's build-cache identity and
of `oak test`'s replay fingerprint, so a rebuilt archive is never served from
the cache and a replay against a different archive is refused.

Link inputs are trusted exactly as the module's own source is: the compiler
checks the Oak program, not the archive. Code in a linked object runs with
the program's authority, and nothing in the manifest asserts anything about
it — the trusted-adapter manifest of `oak test` (`110-testing.md`, "Trusted
native adapters") is the place for pinned digests and a determinism
contract; `link` is the general mechanism a module uses to carry its
runtime.

## 5. Compile order and cycles

The packages of a build form a directed graph whose edges are imports. The
graph must be acyclic (`OAK-M0104`, naming one concrete cycle). Packages are
elaborated in dependency order — every package after every package it imports —
computed by Kahn's algorithm with deterministic tie-breaking
(`modules.Order`). `Oak.Modules.Order` proves that every placed package
follows its imports (`order_ordered`), that placed and stuck packages together
are a permutation of the input (`order_perm`), and that in a closed graph every
stuck package imports a stuck package (`order_stuck_cycle`) — the stuck set is
a cycle witness, never a lost package.

## 6. Visibility, opacity, and sealing

### 6.1 `pub`

A package-level declaration — function, method, value, type, interface, or tag
schema — is **exported** when prefixed with `pub`; otherwise it is private to
its package. A qualified reference to a private member is rejected
(`OAK-M0106`); to a non-existent member, `OAK-M0105`.

What a protocol and a `literals` declaration project are declarations of
the package too (`112-protocols.md` §2, `113-literals.md` §2): each projected
function, value and type is a member of it, exported when the declaration is
`pub` and private otherwise, given the package's internal name (section 7),
and named by an importer as any member is: through the import's alias
(`m.name_legal`, `m.NameState`), or with no qualifier where a selective or an
open import binds it (section 3.2). No package writes a projection of another
with no qualifier that it has not bound, and none writes what the root
projects (section 7). Two packages may each declare a protocol, a `literals`
declaration or a concurrent test (`110-testing.md`) of one name. One kind of
projection keeps its name in every package: the marker types of a resource
that carries its protocol's state in its type are named by the states
(`112-protocols.md` §5a), and two packages whose protocols over such
resources share a state's name are refused (`OAK-M0301`). And the pass reads
what a protocol projects among the package's own declarations: a protocol
whose step carries a refinement that another package declares is projected
under names of the whole build, as every protocol was.

```oak
pub make: (x: i32, y: i32): Point = Point { x: x, y: y }
abs: (v: i32): i32 = v < 0 ? 0 - v | v        // private helper
```

`pub` is accepted in `package main` (it affects only the API snapshot, section
10). `pub` alone never gives a dependency's function a C ABI name; a
`export("symbol")` marker on a `pub` function of any package does
(`92-ffi.md` §2.9), and the root package's `pub` functions are exported to C
implicitly as `oak_<name>`. Encapsulation is decided at elaboration: `Oak.Modules.Visibility.lookup_never_private`
proves a qualified reference never resolves to a private declaration, and
`lookup_exported_resolves` that every exported one is reachable.

### 6.2 `pub(opaque)`

`pub(opaque)` on a type declaration exports the **name** and hides the
**definition**. Outside the declaring package a value of the type can be
named, held, passed, returned, and compared only through the package's
exported functions; constructing a literal, reading a field, naming or
matching a variant is rejected (`OAK-M0110`,
`Oak.Modules.Visibility.opaque_projection_local`). Inside the package the type
is ordinary. Generic opaque types hide the definition of every instantiation.

```oak
pub(opaque) Point: type = struct { x: i32, y: i32 }
pub make: (x: i32, y: i32): Point = Point { x: x, y: y }   // the only constructor
```

An opaque type's representation is not public ABI: changing it is a patch
change (`82-package-semver.md` section 2), and signatures mentioning the type
spell it by name, so the representation never leaks into the snapshot. `pub(opaque)` applies to
type declarations only; on a value or function it is a parse error.

### 6.3 Signatures and sealing

A **signature** is an inline record shape whose members are value members
(`name: Type`) or abstract type members (`Name: type`). Sealing an import to a
signature does three things:

1. **Narrows**: through the sealed alias only signature members are visible
   (`OAK-M0109` for anything else; `lookup_sealed_subset`).
2. **Checks membership and kind**: the package must export every member, type
   members as types and value members as values (`modules.Conforms`,
   `OAK-M0109`).
3. **Checks types exactly**: each value member's declaration must have exactly
   the signature's type, where a sibling type member denotes the package's
   type of that name (`OAK-M0113`, checked by the type checker after the
   program). No widening, no narrowing — the explicit-contract rule of
   `25-type-inference.md` section 4.

Because a sealed client depends on exactly its signature, whether a new
version of the dependency still satisfies it is decidable from the
dependency's API snapshot alone: `oak mod compat dep-api.json` checks every
sealed import of a module against a snapshot, and `oak mod upgrade` picks the
highest of several candidate snapshots that does (`82-package-semver.md`
section 8). The loader records each sealed import's members and canonical types for
this purpose (`ModuleInfo.Sealed`).

```oak
h: { Key: type, key: (u64) -> Key, hash: (Key) -> u64 } = import("example.com/hello/fnv")
k: h.Key = h.key(2)
```

Sealing never widens: whatever resolves through a sealed import resolves to
the same declaration through the unsealed import (`lookup_sealed_narrows`).

A signature may be written inline, declared in the importing package
(`Hasher: type = { Key: type, hash: (Key) -> u64 }`), or exported by another
package and named as `alias.Hasher`. Signature shapes are compile-time
interfaces: they are never emitted as runtime records.

**Abstract type members are fresh types.** A `Name: type` member is ML's
opaque ascription: each sealed binding gets a *fresh nominal type*
`h.Name`, distinct from the package's own type and from every other sealed
binding's (`h.Key` and `g.Key` of two seals of one package do not unify).
Values acquire and shed the fresh type only at the sealed boundary: the
elaborator rewrites `h.f(args)` so that arguments in abstract positions of
`f`'s signature are unwrapped and an abstract result is wrapped by
compiler-only coercions (`__abstract_<fresh>`, `__concrete_<fresh>`) that the
checker admits exactly between the fresh type and its underlying type
(`OAK-M0113` otherwise) and the backend emits as identities over a typedef
alias. Function-valued members with abstract types must be called directly.
Inside the importer the fresh type is opaque (`OAK-M0110`): its definition is
unreachable. Only declared records and ADTs can be sealed abstract.

**Sharing.** `Name: type = T` shares a type member: it stays transparent and
the package's type must be exactly `T` (`OAK-M0113`) — the `with type`
constraint. Signature types are monomorphic in v1.

### 6.4 What privacy means

Privacy is a **static** rule. The whole program is compiled into one C
translation unit, so a private function is present in the emitted C; it is
unreachable from Oak source outside its package because the elaborator refuses
to resolve it, and unspellable because its internal name is reserved (section
7). Privacy is encapsulation for correctness and evolution, not secrecy.

### 6.5 Methods stay with their type

A method (`fn (r: T) m()`) may be declared only in the package that declares
its receiver type (`OAK-M0114`). Uniform call syntax (`10-syntax.md` §13)
gives every exported function of that package the same call shape —
`p.shift(1)` for `geo.shift(p, 1)` when `p: geo.Point` — without declaring a
method: the receiver type's package is the only other package searched, so
a call's meaning never depends on which unrelated package is compiled. Oak's interfaces are implicit, so there are
no instances to collide, but two packages attaching same-named methods to one
imported type would make method lookup depend on which package is compiled —
Go's rule, adopted for the same reason. Operator definitions
(`10-syntax.md` §14) follow it too: an `operator(+)` binding for a type
lives in the type's package and travels with the type to every importer.

### 6.6 Derived declarations

A declaration-form function whose definition is `derive.<kind>` receives a
compiler-synthesized body computed from its parameter type's declaration, the
pattern of `c.extern("symbol")` (a typed interface whose body the compiler
supplies):

```oak
Point: type = struct { x: i32, y: i32 }
point_eq: (a: Point, b: Point): Bool = derive.equal
point_hash: (v: Point): u64 = derive.hash
```

- `derive.equal` requires `(a: T, b: T): Bool` and compares field by field
  (records) or variant by variant with payloads (ADTs).
- `derive.hash` requires `(v: T): u64` and mixes fields, or the variant index
  and payload, with shift-xor steps that never overflow-trap.
- `derive.compare` requires `(a: T, b: T): Ordering` with
  `Ordering: type = Less | Equal | Greater` in scope, and orders records
  lexicographically by field and ADTs by variant index then payload. The core
  prelude declares `Ordering` (`84-cmp.md`), so a program that imports any
  standard library package, or `import(std)`, has it in scope and must not
  declare its own; a program that imports none declares it. The `Ordering`
  of a request is the declaration its result names where the request is
  written (section 3.4): the package's own, one that it imports by name, by
  opening a package or through an alias (`a.Ordering`), or the library's.
  The request is held to that declaration, a sum type of the three variants
  without payloads whose own name is `Ordering`, and the derived function
  returns it. What another package declares under the name, and how the
  packages' paths sort, is nothing to the request: a package with an
  `Ordering` of its own derives under it beside a root, or beside any
  other package, that declares one too. A package may order one type under
  two such declarations, by a request for each.
- `derive.format` requires `(v: T, dst: [*]u8): Result[u32, TextError]`
  (the strings library's `TextError`) and renders `Point { x: -3, y: 42 }`
  or `Line(3)` into the caller's span through the library's text builder —
  bounds-checked writes, no allocation, decimal integers, `true`/`false`.
  The function returns what the library's builder returns, so the
  `TextError` its result names must be the library's: that of the text
  `import(std)` splices, or that of the `strings` package, written through
  the alias or imported by name. A request whose result names a `TextError`
  that the program declares is rejected where it is written (`OAK-M0202`),
  in the root, in a nested module and in a package alike.
- `derive.reserved_zero` requires `(v: T): Bool` over a record and returns
  whether every field named `reserved` or `reserved_*` is zero — a
  fixed-width integer against its typed zero, a `Bool` as `false`, a fixed
  array of those element by element in a canonical bounded loop — and asks
  a nested record that holds reserved fields the same through its own
  helper. It is the wire record's two-sided check (`40-records.md` §6a):
  `assert(header_reserved_zero(h))` before a write and after a read
  (TigerBeetle's `Header.invalid()`, `docs/notes/tigerbeetle-2026-09.md`
  lesson 1). A record with no reserved field anywhere, or a reserved field
  that is a view, span, string, or record, is rejected (`OAK-M0203`): a
  check that checks nothing is not derived.
- `derive.test_generate`, `derive.test_encode`, and `derive.test_decode`
  derive a test-command sum type's tape generator, `TestCommand` packing, and
  range-checked decoder (`110-testing.md`, "Typed commands"); the type is the
  return type, the parameter, or `Option`'s argument respectively, and they
  require `import(testing)` (and `import(std)` for `Option`). The `Option`
  of a decoder is the declaration its result names where the request is
  written, as the `Ordering` of a comparison is, and the decoder returns
  it: the library's, or one that the program declares or imports, in any
  package.
- Members may be fixed-width integers, `Bool`, declared records or ADTs, and
  concrete instantiations of generic ones (`Pair[u8]`, `Wrap[u16]`),
  recursively; helpers are generated once per type or instantiation, the
  instantiation's shape obtained through the same substitution authority the
  type checker uses (`typechecker.SubstituteTypeAST`). Anything else is
  rejected (`OAK-M0203`); a generic template itself is not derivable over,
  only its instantiations.
- A name of a builtin type that a request writes alone is the builtin,
  whatever the program declares under the name (`20-types.md` §11.0c): the
  type a function is derived for, a member, a payload, an argument of an
  instance. The checker has typed the values so, and the derive asks the
  checker's list of those names before it asks the program's
  declarations. So a member of a builtin type that no derive has a rule
  for (a float, `u128`, `ptr`, `uptr`) is rejected (`OAK-M0203`) beside
  a declaration of its name as it is without one; a request for a
  builtin type is rejected (`OAK-M0203`) as a type that is not declared;
  and `derive.reserved_zero` asks no member of a builtin type for a
  check of its own. The base of a type application does not stand alone
  and is read among the declarations, as the checker reads it: beside
  `u8[T]: type = struct { v: T }` a function is derived for `u8[u16]`.
- Derivation is admitted only in the package declaring the type
  (`OAK-M0204`): it reads the definition, so `pub(opaque)` types derive their
  operations at home and export them as ordinary `pub` functions.
- Unknown kinds (`OAK-M0201`) and mismatched signatures (`OAK-M0202`) are
  rejected. `derive` is a reserved qualifier, never an import alias.

The body is built as typed Oak syntax from the declaration's field order and
variant list — one fact, one generator — the same nodes the parser produces
(`compiler/synth.go`), and checked by every gate like handwritten code; no
source text is templated and reparsed. Each generated helper carries the
owning type's package in its resolution context, so the opaque-projection
rule sees it as the type's own package, and a distinct position per node, so
position-keyed records never alias. This is the same mechanism as tag-driven
codec derivation (`71-codecs.md`), generalized: Haskell's `deriving` and
Rust's `#[derive]` without a new syntax axis. Generated helper names carry
the reserved `__`, so they cannot collide with user identifiers. The helper
of a comparison and of a decoder writes the declaration its request's
result names, so a type has one for each such declaration: the first keeps
the name of the type's helper, and one for a second declaration takes that
name and a number (`__derive_compare_Point__2`). A helper's
own parameters and locals (`a`, `b`, `v`, `dst`, `h`, `ok`) are plain
names, and a helper is a function of the package, where a parameter may
not be spelled like a declaration in scope (`OAK-T1003`): one that the
program declares a function or a binding under takes the reserved
`__drv_<name>`, so that `v: u32 = 7` beside a `derive.hash` is the program
it reads as (`90-backend.md` §17).

A call of a builtin in a generated body is the builtin's, whatever the
program declares under its name (section 3.4): the builder that makes the
body has one function for a builtin's call, one for a library member's,
one for a helper's and one for a refinement the generator means, and none
that writes a call by a bare spelling.

### 6.7 Generic packages

A package may declare parameters after its name and is then a template that
every import instantiates:

```oak
package pair[T, N: u32]

pub Pair: type = struct { first: T, second: T }
pub capacity: (): u32 = N
```

```oak
bytes := import("example.com/hello/pair")[u8, 3]
words := import("example.com/hello/pair")[u32, 10]
```

Each distinct argument list is a distinct package (identity
`path@atom,atom`, section 7): its declarations are copies in which each
parameter is replaced by its argument, its imports resolve normally, and
its exports are looked up like any other package's. Arguments are primitive
types, integer constants, the importer's own declared types, or imported
types, resolved as the importer would resolve them (`OAK-M0302` otherwise);
the import must supply exactly the declared arity, a non-generic package
takes none, and a generic package cannot be the root of a build
(`OAK-M0305`). A declared parameter contract (`package pair[T: Keyed]`,
naming a record shape or interface of the package) is checked **at the
import site**: the argument must satisfy it (`OAK-M0303`), the same
predicate generic functions use, before the instance body is checked as
concrete code.
This is Oak's functor: monomorphized at import, with the package as the unit
of parameterization and no runtime object.

**What an argument is.** An argument is written in the importer, which may
be any package: the root, a nested module, a package of the module or of
another. It means what the importer's scope gives it:

- a builtin type's name is the builtin, whatever the importer declares
  under it, as it is wherever a type stands (`20-types.md` §11.0c);
- a type the importer declares, in any of its files;
- a type of another package: named with the import's alias (`geo.Point`),
  bound by a selective or an open import, or declared by a module nested in
  the importer. It is a reference to that package's member like any other
  (sections 3.4 and 6.1): a name the package lacks is `OAK-M0105` and one it
  keeps private `OAK-M0106`, at the argument. An alias, a selective name
  and an open import are names of the whole package (section 3.3), so the
  import that binds the name may stand below the import that takes it as
  an argument, or in another file;
- an application of a generic type (`Box[u8]`, `geo.Ring[u8, 8]`) and an
  array type whose length is written as a number (`[4]u8`), of arguments
  that are themselves arguments;
- an integer constant, written as a number.

A function, a binding, an interface, a tag schema, a named constant, a
record shape written in place, a view and a span are no arguments
(`OAK-M0302`), in every importer.

A parameter declared with an integer kind is a **value parameter**
(`N: u32`), and its argument is an integer constant of that kind. The
kinds are those of a generic function's value parameter (`20-types.md`
§11.0), and the argument is held to the kind where the import writes it,
by the question a call of a generic function asks of a type argument and
with its words (`OAK-T1501`, `literal 300 does not fit in type u8 (const
parameter N)`); a kind that is none of them is a requirement the package
does not declare (`OAK-T0101`), as it is for a function. In the instance
the parameter is the number, as it is in a specialization of a function.

**The instance is the package at those arguments.** What stands in the
instance where a parameter stood is the argument as the importer meant it,
and nothing in the instance reads it as another name. A member of the
generic package, an alias it imports, a parameter, a local or a type
parameter of one of its functions may be spelled like the argument's
name, or like another parameter of the package: each is the package's own,
and the argument is the importer's. The substitution is of all parameters
at once. The package's own text names nothing of its importer (section
3.4), at an argument as at any other: `Ow` written in the generic package
is unbound also where the import says `[Ow]`. A name after a dot is a
label, and a field, a variant or a method of the package under a
parameter's spelling is not written over. A diagnostic about the body of
an instance stands in the generic package's file, at the parameter; one
about an argument stands at the argument, in the importer's file.

Two imports are one instance exactly where they name one generic package
at the same arguments, as resolved: `Ow` written in the package that
declares it and `m.Ow` written by another importer are one argument. An
application and an array type have atoms of their own (section 7), so
`Box[u8]` and a type named `Box_u8` are two arguments.

A method declared in a generic package on its parameter (`fn (r: T) m()`)
is a method on the argument's type, which the instance does not declare:
where the argument is a declared type it is refused by the rule of section
6.5 (`OAK-M0114`). A module nested in a generic package is a package of
each instance (section 3.5), and its text reads the parameters.

**Not settled.** Four things about a generic package are not decided, and
the compiler does the following until they are:

- *A name the package binds under its parameter's spelling.* A generic
  function may not bind its type parameter's name (`OAK-T1007`,
  `20-types.md` §11.2); this section has no such rule. The spelling then
  means what the text binds, as any name does (section 3.4): a member of
  the package throughout the package; a parameter, a receiver and a type
  parameter throughout their declaration; a local, a pattern's binder, a
  quantifier's and a literal's parameters and a function declared in a
  body where they are in scope. Where a type stands the name is a type,
  so a value the body binds does not take it there. One form has no
  reading the copy can keep: the parameter written as a callee (`T(x)`)
  or as a type argument in brackets after a callee (`f[T](x)`) inside the
  scope of a value the function binds under that spelling. It is refused
  with the function's code (`OAK-T1007`), at the binder.
- *A generic package that hands its parameter on*
  (`inner := import("...")[T]` inside `package outer[T]`). A parameter is
  none of the arguments listed above, and the import is refused
  (`OAK-M0302`), in the file of the package that writes it.
- *A member of a sealed import as an argument.* A type member of a sealed
  import is the importer's fresh type (section 6.3), opaque for the
  importer and for no other package. An argument named through a sealed
  import is refused (`OAK-M0302`).
- *`never` and `any` as arguments.* They are no arguments
  (`OAK-M0302`), except beside a declaration of the importer under the
  name, where they are the builtin, as every builtin type's name is.


### 6.8 Tag schemas are package members

A tag schema (`json: tag = { name: string }`, `40-records.md` §12) is an
ordinary package-level declaration: private unless `pub`, renamed to its
internal name like any other, and named from another package as
`alias.schema` in a field's tag list (`x(wire.json: "px"): u32`). Two
packages may each declare a `json` schema without colliding. Codec
derivation recognizes the json schema under any package's spelling.

## 7. Elaboration and naming

The elaborator (`compiler/modules.go`) is the single resolution authority for
package members. For each imported package, in dependency order, it renames
every package-level declaration to its **internal name** and rewrites every
qualified reference in importers to that name; the root package keeps its
source names, except a function spelled like a compiler builtin, which takes
the internal name `0fn_<name>`, and a type or a value under a name the
language means, which takes `0own_<name>` (section 3.4). The type checker, borrow
checker, discipline analysis, lowering, and backend never see an import.
A function or a binding of the root that is spelled like a floating-point
intrinsic or like a compiler-known library (`c`, `arm64`, `simd`) takes
the internal name too where another package writes the spelling, or where
the spliced bootstrap library calls the intrinsic or names a member of the
library: such a name steps aside for a binding wherever a stage finds one
(`20-types.md` §11.3.5, `92-ffi.md` §2), and under its own name the
root's would be found from every package and from the library. A file
compiled alone is the root of its program, and the rule is the same for
it (`compiler/stdlib.go`).

Because the root keeps its names, they are the one part of the flat program
that another package's source could spell. So in every package but the
root, an identifier that is spelled like a member of the root, and that the
package neither declares nor binds through an import, takes the form
`0fn_<name>` as well, binders and uses alike, the way a member is renamed:
it then names what its own function binds under the spelling, and nothing
where nothing does, which is the unbound name of section 3.4. This does
not touch the root's declarations, and a package that writes no such
spelling is elaborated as before; a diagnostic and the emitted C spell the
name as the source does. Two kinds of identifier keep their spelling against
the root's names, because they name nothing in scope: the callee of a call
the language defines (`len(v)`, a layout query `size_of[T]()`), and the
custody state of an owned buffer (`92-ffi.md` §2.8.5), which beside a
member of its own package under the spelling still takes the member's name
(requests note, D110). Six more keep it beside every declaration, the
package's own and one it imports by name as well as the root's, as a label
does in the root's own text (section 3.4; requests note, D103): the field
an `offset_of[T](field)` query names, where the query is the name before
one bracket; the names a protocol gives its own vocabulary, a transition
with the step of a fairness assumption, a state, a fact and its markers
(`112-protocols.md` §1); the callee of a quantifier form of a protocol's
line, `count`, `all`, `any` or `none` in a guard, in an effect and in a
side of a liveness property, which the protocol's lowering reads by its
spelling, with the field the two-argument form names
(`any(data.peers, acked)`); the word `receiver` in the clause of the
function a transition goes `via`, which marks the receiver of a method
(`via Handle.close(consumed receiver)`, `112-protocols.md` §5.1); the
subject of a refinement's predicate, `value` in
`Small: type = u32 where value < 50`, which the checker binds for the
predicate (`20-types.md` §12); and the data of a protocol in a guard, in
an effect and in a side of a liveness property, `data` in
`when data.level < 9 then { data.level = to }`, which the protocol's
lowering binds in the functions it writes (`112-protocols.md`). Taken for
a name, each was given the name of a member of its package under the
spelling, and stepped aside for a member of the root:
`offset_of[Rec](count)` beside a package's `count` asked for a field the
record does not have, a transition `held` beside a member `held` was a
step under another name, a guard `count(data.acks) >= u32(2)` beside a
function `count` of its package called that function, so that the
program built to another value than the same text in one file, a root
with any declaration under `value` refused every refinement of every
package it imports, and one under `data` every protocol with data; given
the name of a member `data` of its own package, a guard read that member.
The binder of a quantifier's predicate form
(`count(data.peers, p, p.acked)`) binds its uses and is renamed with
them. One file refuses a protocol with data beside a
declaration under `data`, `state` or `step`, the parameters of the
functions the lowering writes (`OAK-T1003`); a package does not yet, and
reads the protocol's data. The name of a builtin type or of a
compiler-known library keeps its spelling as well, since it means the
language's in every package, and so does the name of a floating-point
intrinsic; where the root declares a function or a binding under one of
the last two, the root gives it up.

**A builtin type's name where a type stands is not renamed.** A package
may today declare a type under the name of a builtin type, and a file may
import such a name or open its package (whether a declaration may take
the name at all is road map decision Q74). Written alone where a type
stands, the name is the builtin in every package, as it is in one file
(`20-types.md` §11.0c): the elaborator leaves the identifier as it is
written, in a package's own files and in a file that imports the name.
It tells the place from the syntax, before the checker runs: the type of
a parameter, of a variable and of a result, the payloads and field types
of a type declaration, the fields of a protocol's data and of a tag's
schema, the signature an import is sealed to; and inside a type written
in one of them, the element of an array type, the arguments of a type
application, the parameters and the result of a function type
(`(u8) -> u8`) and the field types of a record type written in place
(`{ rest | held: u8 }`). After the colon of a type parameter the name is
the integer kind of a value parameter where it is one of those kinds
(`[N: u32]`, `20-types.md` §11.0), and a requirement the package
declares otherwise, as the checker reads it. A single bracket after an
expression is a subscript and a type argument alike (`xs[i]`,
`same[u8](x)`, `size_of[u8]()`). The bracket of a layout query and of a
reinterpreting cast (`view_as[u8](v)`) holds a type by its form, and the
identifier is left. Any other takes the spelling of the declaration in
scope, as a subscript reads it, and the checker gives the builtin's back
where the bracket is the type argument of a generic function. The name of
a record literal, the left of a member access and the base of a type
application are the declaration's and are renamed. A qualified name
(`m.u8`) says its package and is the declaration. An import whose only
use was such a written type is unused (`OAK-M0107`, section 3.3).

**A package's own text is read as one file reads it.** What a package
means by a name the language means, under which it declares something or
imports something by name, is what one file means by it. The elaborator
asks one reading, for the root, which gives such a name up (section 3.4),
and for every other package (`compiler/builtin_shadow.go`, `ownReading`).
A name that is called is the declaration's where that is a refinement,
whose construction a call is in every scope (`20-types.md` §12), and
where it is a function or a binding that holds one. Beside any other
declaration the call is the builtin's: a binding that holds no function
is never called, and a type that is no refinement is not called by its
name. So `u16(x)` beside `u16: u32 = 7` is the builtin's conversion, and
`len(xs)` beside `len: u32 = 7` or beside a record `len` is the
builtin's, after a dot as before one. A builtin type that has no
constructor (`Bool`, `never`, `any`) is not called: the name is looked
up, and finds the declaration. A floating-point intrinsic steps aside for
what the scope of values holds under its name, a value and the name of a
record, and for no other type (`20-types.md` §11.3.5). The callee of a
layout query, the name before its type argument, is the query's beside
every declaration of the package but a callable without a body of its
own. A query is a call, `size_of[T]()`, and so is a reinterpreting cast,
`view_as[U](v)`: the same spelling without a call is an index expression
like any other and the declaration's, the application of a type
declared under the name where a type stands (`b: size_of[u32]`) and the
subscript of a value (`size_of[1]`), whose bracket is then no query's
bracket either. And a query is written with one bracket: through two the
call is the declaration's, a generic function of two parameters called
with both (`size_of[u8, i64](r, 0)`) and an element of a value of two
dimensions (`size_of[0][0](x)`), as the checker reads it in one file. A
generic refinement under the name of a query or of a
cast (`size_of[N: u32]: type = u32 where value < N`) is constructed by a
call of its application, `size_of[50](42)`, and only what the bracket
holds tells that call from the query. The checker reads the bracket, in
the pass that gives every application of a generic refinement its
instance (`20-types.md` §12.1), and one file has three outcomes there:
an integer literal for each parameter is the construction; a name is
left without a word, and the call is the query's or the cast's
(`size_of[T]()`); any other expression is refused in the pass's words
(`OAK-T0602`), and the call is then read as the language's, which adds
the cast's own refusal. The elaborator therefore leaves such a callee
the spelling the program wrote, and the pass asks what that spelling
means in the package the callee stands in, a declaration of the package
or one it imports by name: the three outcomes are the checker's in a
package as in one file. Beside a parameter or a local of its own function under
the name a callee is read the same way; where that binder holds a
function, which the checker learns, the checker gives the binder and
the calls in its scope one name. Before the two were one reading,
`size_of[i16]()` beside
a package's `i16: u32 = 7` gave the size of the binding's type, 4, in a
package, and the builtin type's, 2, in one file (requests note, D103).

The construction of a refinement that a package declares under such a
name is the declaration's, and the judgments that read a call from the
syntax, by the name of its callee, read it under the name the program
wrote, as they read it in one file (`typechecker`, `writtenCalleeOf`):
whether the initializer of a top-level binding is a constant
(`60-effects-allocation.md` §10a), whether the condition of a static
assertion is one, what a literal offset is, what a bound is known
through, and which call may run the program. So `stored := u8(257)`
beside a package's `u8: type = u16 where value < 300` is the constant it
is in one file, evaluated with the predicate asked, where a package
refused it as a call (`OAK-T0501`). The name is read so only where the
program wrote it by itself, in the package's own text or in a file that
imports it by name or opens its package: `p.u8(257)` is spelled like
nothing the language means. One file reads the construction of a
refinement under a name of its own as a call there, and so does a
package; whether the construction is a constant form under every name
or under none is not settled.

**A variant keeps its written name.** A variant's name is a label, and no
package renames it. A type that is another type (`Ow: type = u16`) has
one variant, named like the type, by which a value is made and read:
`Ow.Ow(300)`, `.Ow(300)` where the position gives the type, a match on
`.Ow(w)` (`30-adts-patterns.md`). Its declaration takes the internal
name and that variant keeps the name `Ow`, as the variants of every sum
type do, so the three forms mean in a package, in a module declared
inside a file, and in a file that imports the type by name, opens its
package or writes the type with its package (`m.Ow.Ow(300)`,
`v: m.Ow = .Ow(300)`) what they mean in one file. A stage that tells
such a type by the name of its one variant reads the declaration's
written name for it (`typechecker.VariantNamesDeclaration`).

The internal name of declaration `name` in package `path` is

```text
escape(path) ++ "__" ++ escape(name)
```

where `escape` keeps ASCII letters and digits, maps `_ / . -` to `_u _s _d _h`,
and any other code point to `_x` plus six hex digits. Escaped text never
contains two adjacent underscores, so `__` occurs exactly once and the name
decodes uniquely (`Oak.Modules.Mangle`: `unescape_escape`, `escape_noDouble`,
`decode_mangle`, `mangle_injective`). The backend adds its usual `oak_`
prefix: `oak_example_dcom_shello_sgeometry__make`. Diagnostics demangle
internal names back to `path.name`.

**Reserved identifiers.** User identifiers may not contain `__` or end in
the backend-owned `_neon_abi` or `_rvv_abi` suffix (`OAK-M0108`). Every
internal package name contains `__` (`mangle_reserved`), so user code can
never spell — or capture — an internal name. `0fn_<name>` begins with a
digit, which no identifier does, and has no `__`, so it is neither a user's
name nor a package member's; so does `0own_<name>`, the name a type or a
value of the root stands under where the program gave it a name the
language means (section 3.4), which is another spelling than a
function's because a binder of function type under a called builtin's
name takes `0fn_<name>` in every package; so does `0in<n>_<name>`, the
name the checker keeps a generic function declared inside a body under,
and `0spec_<spelling>`, the name it keeps an instance of a generic
function under where the instance's spelling holds no package's `__`
(`20-types.md` §11.2). The suffix reservation likewise
keeps a source declaration from colliding with the generated native entry of
a fixed-vector function. These checks run before elaboration introduces any
internal spelling.

The rule is one rule for every program. A file given alone is held to it
by every command, as the files of a directory and the inputs of a session
are, and so are the files `oak test` joins. The identifiers are read as
the file wrote them: before a `return` is lowered (`10-syntax.md` §2e), and
before a command adds the declarations it generates, whose names are the
compiler's to spell (the obligations of `oak prove`, `125-verification.md`
§2a). A declaration of the program is therefore never taken for a generated
one, by its name, in any lane.

**A file `oak` wrote.** One kind of file is written by `oak` itself and
given to the compiler alone: the witness driver of the prover written in
Oak (`125-verification.md` §4), which holds the text of a program and,
after it, the obligations generated for that program, under the names the
compiler gives such declarations. `oak build --generated` is the door for
that file, and it is internal: the tools of the compiler pass it for a file
they wrote, and a program has no use for it. The door opens for the
sequence `__` and for nothing else. The file is still held to one
declaration of a name (section 2), to the place of its imports (section
3.2), to the native ABI suffixes, and to every check after these; the
option takes one file and builds it through C. It gives a name no meaning
of the compiler's: a backend that lowers a builtin to a function of the
standard library is told which function that is by the build, from the
packages the loader took in, and does not find it by a spelling
(`70-strings.md` §8), so a function of such a file that is spelled like an
internal name is the file's own.

**Scope is per package.** The flattened program is an implementation device,
not a scoping rule. The names legal inside a package — its locals,
parameters, and receivers — are determined by that package's own
declarations and its imports, never by which package happens to be the build
root. Concretely, the no-shadowing rule (`20-types.md`, "Oak does not allow
shadowing") is checked against the **declaring package's** scope: a local in
package `view` may be named `rank` even though the root package exports
`rank`, and a local inside the standard prelude may be named `maximum` even
though the program that imports the prelude declares `maximum`. A use of
`rank` in `view` that `view` does not bind is an unbound name, and not the
root's `rank` (section 3.4). The root
package keeps the whole rule, because everything visible to the root — its
own declarations and the prelude's unqualified exports — is unqualified
there. Imported packages' renamed declarations can never collide with a
local (no user identifier contains `__`), so the rule bites only in the two
directions just named. This is law 6 of section 12. The spliced bootstrap
library is its own package for this purpose (identity `std`), and the
tokens of every package are stamped with their package, so the checker
reads the declaring package of any binding from the binding itself. The
borrow checker follows the same scope when it works out which globals a
function reaches: a parameter or a local spelled like a global of another
package is not that global (`50-borrowing.md` §2).

**Methods** are looked up by label through their receiver type and are not
renamed themselves (the receiver type is). Everything else a package declares
— functions, values, types, interfaces, tag schemas — is renamed; field tag
namespaces are strings on record fields and are rewritten through the same
lookup. Renaming is consistent across a package — binders and uses alike — so
shadowing inside function bodies is preserved.

Every token of every package is stamped with `package#file` in its
`SemanticContext`, keeping position-keyed resolution records distinct across
packages (the mechanism the stdlib and generic instantiation already use),
telling the type checker which package a projection comes from, and letting
every diagnostic name the file and position of its primary cause. The tokens
of a specialization are the template's, with the instance after the stamp
(`package#file|instance`); a reader of the stamp takes the package and the
file from before the `|` (`token.Token.Origin`), so a diagnostic, a `#line`
directive and a failed assertion in a generic function name the file the
function is written in.

A generic package instance has identity `path@atom,atom` (arguments resolved
to primitive names, constants, or internal type names). Import paths contain
no `@` and atoms no `,`, so the identity decodes uniquely and mangles
injectively like any package path. One argument has one atom and two
arguments two: a type of the root is its name and a type of any other
package its internal name; an application of a generic type and an array
type are written in the encoding of an instance's symbol
(`__oak_spec__Box__u8__`, `20-types.md` §11.2), which keeps every boundary,
where an underscore between the parts gave `Box[u8]` the atom of a type
named `Box_u8` and the two imports one instance; an integer is the number
the import writes. A diagnostic spells the atoms as the source does
(`example.com/hello/pair@example.com/hello/geo.Point.make`). A sealed
binding's fresh abstract type `h.Key` has internal name
`mangle(importer@h, Key)`.

## 8. Diagnostics

Family `M` (`15-diagnostics.md`). Structural tests assert each code.

| Code | Meaning |
| --- | --- |
| `OAK-M0101` | import path outside the grammar of section 3.1 |
| `OAK-M0102` | import cannot be resolved to a package (no module, missing or empty directory, unavailable standard library package) |
| `OAK-M0103` | package clause missing, disagreeing between files, invalid, or not matching the directory segment; `package main` imported; duplicate type/interface declaration |
| `OAK-M0104` | import cycle (one cycle named) |
| `OAK-M0105` | `alias.name`: no such member |
| `OAK-M0106` | `alias.name`: member not `pub` |
| `OAK-M0107` | alias misuse: used as a value or redeclared, bound twice inconsistently, colliding with a declaration or compiler-known library, unused import |
| `OAK-M0108` | identifier or alias contains `__` or ends in a reserved native ABI suffix |
| `OAK-M0109` | sealed import: member outside the signature, or the package lacks a signature member with the demanded kind |
| `OAK-M0110` | projection of a `pub(opaque)` type outside its package |
| `OAK-M0111` | `import(...)` in an illegal position; imports after declarations; bootstrap import bound or sealed |
| `OAK-M0112` | manifest error: malformed `oak.mod`, dependency module not locatable, module path disagreement |
| `OAK-M0113` | sealed import: member type differs from the signature |
| `OAK-M0114` | method declared outside the package of its receiver type |
| `OAK-M0115` | `open import` binds a name that is already bound (section 3.2) |
| `OAK-M0116` | ill-formed nested module (section 3.5) |
| `OAK-M0117` | unqualified use of a name that is in scope only as `alias.member` of an imported package; the diagnostic names the package and the qualified spelling (section 3.4) |
| `OAK-M0118` | library sugar that resolves to a member of a standard library package the program does not import; the diagnostic names the import to add (section 9) |
| `OAK-M0119` | an import of a package by path, or a nested module, in a source that is compiled without the package loader: the joined files of a package without a package clause under `oak test` and `oak prove` (`110-testing.md`), and the one file of the commands that take a self-contained file. A file given to a command by itself is loaded as a package (section 2) |
| `OAK-M0201` | `derive.<kind>`: unknown kind |
| `OAK-M0202` | derived declaration: signature does not match the kind |
| `OAK-M0203` | derivation over an unsupported type or member |
| `OAK-M0204` | derivation outside the type's declaring package |
| `OAK-M0302` | generic package argument not resolvable to a type or constant |
| `OAK-M0303` | generic package argument does not satisfy the parameter's declared contract |
| `OAK-M0305` | generic package arity: arguments missing, unexpected, or wrong in number; generic package as build root |

Module diagnostics carry the file path in their title; multi-file source
mapping of every downstream diagnostic remains the recorded debt of
`110-testing.md`.

## 9. The bootstrap standard library

`import(std)` and `import(testing)` remain **prelude-style bootstrap imports**:
they splice the embedded library into the program unqualified, exactly as
before this chapter, and are accepted from any package of a build (loaded once).
They cannot be bound or sealed (`OAK-M0111`). Their names are not `pub` and
are not renamed; a user declaration colliding with a bootstrap export is
rejected as before (`OAK-T1003`, at the declaration's name). Contextual codec forms (`from`, `encode`, `decode`,
`encoded_size`, `decode_located`) are not bootstrap exports and do not
reserve ordinary declaration names (`71-codecs.md` §12).

**The library's text names no declaration of the program.** The spliced
text is a package of its own for the scope of a value (its tokens carry
the package `std`), and the checker has one table of types for the
program. A type of the program under the name of a parameter, a local, a
type parameter or a pattern's binder of a library function was read in
the library's own text: `value: type = struct { v: Bool }` beside
`import(std)` was `OAK-T1003` at a parameter of the prelude; a sum type
under `key` was asked for a variant of the library's (`OAK-T1401`); and
beside a library package imported by its path, a type under `item`
passed the first check and was refused by the check of the optimizer's
rewrite, an internal error of the compiler on a program that is accepted
with the type under any other name. An identifier of the spliced text
that is spelled like a type the program declares takes the spelling an
identifier of a package takes where it is spelled like a member of the
root (section 7), binders and uses alike. The library declares none of
those names at its top, since a declaration of the program under a
library export is `OAK-T1003`, so each is a binder of a library function
and its uses; a label keeps its spelling. A type of the program under a
builtin's name has given the name up (section 3.4) and is under no
spelling the library writes.

**Standard library packages.** The library files are real packages:
`bytes`, `bitset`, `endian`, `utf8`, `strconv`, `buffer`, `array_list`, `varint`, `strings`, `unicode`, `json`, `filters`, `hash_table`, `bitset_algebra`,
`causal_frontier`, `math`, `hash`, `mx`, and `arena` each carry a package clause, import the
library packages they use (`bytes`, `endian`, `utf8`, and `strconv` import nothing,
`varint` imports `bytes`, `strings`
imports `bytes`, `strconv`, `unicode`, and `utf8`, `json` imports `bytes` and `strings`, `filters`
and `bitset_algebra` import `bitset`, and
`hash_table` imports `filters`), qualify their cross-references,
and mark their exports `pub`. `math` (`20-types.md` §11.3.6), `hash`
(`stdlib/README.md`: SHA-256, CRC-32C), `mx` (`20-types.md` §11.3.1a:
MXFP4 blocks), and `arena` (`92-ffi.md` §2.8.4: reservations over a
buffer) are packages only: their names
(`exp`, `log`, `sha256`, …) are too common to enter every program
unqualified, so they are never part of the flat prelude below. `import("json")`
loads json, strings, bytes, unicode, utf8, and the **core prelude**
(`std.oak`: Option, Result, Overflow, the range predicate `index_range_fits`,
and remaining bootstrap helpers), which every
library package builds on unqualified — and nothing else. The legacy flat
prelude of `import(std)` is *derived* from the same sources at build time:
clauses and imports dropped, cross-references de-qualified, concatenated in
dependency order. One source, two spellings; the flat one cannot drift from
the packages. The direction of those imports is itself checked: the layers
of `75-standard-library.md` §6 are held by `stdlib/layering_test.go`. A program may use both: the core types are shared, so a value
from `strings.utf8_decode` and one from the flat `utf8_decode` have the same
`Result` type.

**Builtin namespaces.** One standard library package names language
builtins: with `import("atomic")`, a reference `atomic.M` to a name the
package does not declare, where `atomic_M` is an atomic builtin
(`65-machine-memory.md`, `89-atomic.md` §3), elaborates to that builtin's
identifier rather than to a mangled member. Nothing is wrapped: the
elaborated program is the one the flat spelling produces. A name that is
neither a member nor a builtin is `OAK-M0105` as for any package; a sealed
import exposes only its signature; the rule applies to the embedded standard
library package and to no user package of the same name.

**Library sugar on package spellings.** Derived JSON codecs
(`encode[T, Json]`, `from[T](v).to[Json](dst)`), typed text literals
(`text_literal("...")`), fluent builder calls (`b.append_text(dst, s)`), and
derived formatting generate calls to library functions by their flat names.
The sugar runs after module elaboration and derivation and resolves those
names to the imported packages' internal names; a name belonging to a
library package the program did not import fails closed with a diagnostic
naming the import to add (`encode` needs `import("json")`, text needs
`import("strings")`). The diagnostic is `OAK-M0118`: at the name after the
dot of a fluent call, and at the clause that asked for generated code. The flat prelude keeps the flat names.

This resolution is the **compiler's internal route** and applies only to
syntax the compiler generated. Its table is closed: the exported members of
the sugar packages (`json`, `strings`), whose names carry their package's
prefix, and the listed compatibility spellings of other packages' members
(`bytes_range_fits` for `bytes.range_fits`; `append_bytes` and `append_byte`
for the fluent byte builder of `buffer`). An identifier written in source
text is never resolved through it: with `import("bytes")`, neither
`range_fits` nor `bytes_range_fits` names anything in the importer
(`OAK-M0117`, section 3.4). Only `import(std)` provides flat names.

**What the spliced library names.** The spliced text is a package of its
own for scope (section 7): it names its own declarations and the
language's builtins, and never a declaration of the program. A float
intrinsic it calls (`is_nan` in the testing library) and a compiler-known
library it names a member of (`c` there, `simd` in the flat prelude) are
the language's whatever the program declares under those names, as a
function, a generic function or a binding (section 3.4); such a
declaration reserves nothing and is no conflict.

**What the core prelude reserves.** The core prelude is spliced unqualified
into any program that loads a library package, so its declarations are in
scope unqualified in every package of that program and, because Oak has no
shadowing, a package-level declaration of the root package that repeats one
of its names is rejected, exactly as for `import(std)`. A library
*package's* exports reserve nothing: they are qualified. The reserved set is
therefore the declarations of `std.oak`, which today is larger than the v1
core of `75-standard-library.md` section 5 (it still carries bootstrap
helpers not yet cut into packages); shrinking it to the v1 core is the
recorded migration of that section, and each name moved out of the prelude
into a package stops being reserved.

A program that names `is_valid_utf8` or `str_from_utf8` loads `utf8`
(`70-strings.md` §8), and with it the core prelude, whether it is given as
a directory or as a file: a file given alone is a package build
(`115-tooling.md` §1). So a file that imports nothing and calls the
builtin may not declare `Option` or `Result`, and may name them. A library
package is loaded in such a program, so its library sugar resolves to
packages (above): a fluent builder call names `import("strings")`
(`OAK-M0118`), where the same call in a program that loads no library
package is the flat function of `import(std)`, and a type that only a
library package exports is `OAK-M0117`, with the import to add, where it
is an unknown type in a program that loads none. Whether a builtin should
bring the prelude, and a package for the sugar, into a program that
imports no library is not settled; a file given alone used to be built
without either, and its directory with both.

## 10. Interaction with other chapters

- **API snapshots (`82-package-semver.md`).** The public API of a package is
  exactly its `pub` declarations; `Compilation.APISnapshot` projects only
  those. `pub(opaque)` types contribute their name but no definition or ABI,
  and named types are spelled by name inside every signature.
  `oak mod api --package P` snapshots one package from a directory or a
  single file. Versions
  attach to modules: `oak.mod` may declare `version`, `oak mod api` snapshots
  every package of the module, `oak mod diff`/`oak mod bump` classify the
  change and enforce the exact bump, `oak mod download` refuses an archive
  whose carried `api.json` its source does not honor, and `oak mod compat`
  decides from a dependency snapshot alone whether the module's sealed
  imports still hold, `oak mod upgrade` picks the highest compatible
  candidate, and `oak mod try` decides unsealed imports by building against
  a local candidate through an in-memory `replace`. `oak mod pack` closes
  the producer side. `Oak.Modules.Semver` proves the classification and
  exact-bump laws.
- **Testing (`110-testing.md`).** `oak test` compiles each test directory
  through the package loader with `*_test.oak` files included, so test
  packages import other packages of their module and diagnostics name real
  files. `oak run [dir]` builds a package, compiles the C with the system
  compiler into a temporary directory, runs it, and propagates its exit
  status — a development convenience over trusted local source.
  Trust-by-import for the testing reporter is unaffected: the reporter
  declarations still enter only through `import(testing)`.
- **REPL.** A REPL session is an in-memory root package compiled through the
  loader (`Compilation.WithSessionSources`): imports resolve through the
  module enclosing the working directory, every input passes the type,
  borrow, and discipline gates, and expressions are evaluated by the
  tree-walking evaluator over the elaborated program. `pub`, sealed imports,
  fresh abstract types, generic packages, generic functions, and derived
  declarations behave as in a build: a call of `plus[u8]` runs the instance
  the checker made for it, and a function may be declared after the
  statement that calls it. How a session reads its input, prints a value,
  reports an error, exits and answers a signal is `115-tooling.md` §1 ("The
  session"). Two rules are specific to a session. An import may be
  submitted before it is used: the unused-import rule of section 3.3 is
  waived for the session's own source (`Compilation.WithImportsBeforeUse`)
  and for nothing else, the packages it imports included. And an input may
  be a statement, such as an assignment or a loop, which a source file
  cannot hold (section 2): the session keeps it in its source
  (`Compilation.WithTopLevelStatements`), and the evaluator runs that
  source in order each time an expression is evaluated. The packages a
  session imports are files, under the file's
  rule. The session's machine-sized types have the
  host target's data model (`90-backend.md` §2a), so an expression
  evaluates to what the built program computes; `:intsize` and `:ptrsize`
  report the widths and override them for the session.
  `:obligations` lists the recorded assumptions
  the pipeline left standing for the session program — unsafe admissions,
  unbounded loops, unlowered tail cycles, runtime-initialized globals — the
  exact inputs a proof step would take; `:strict` judges declarations under
  the strict profile, where those assumptions reject; `:lean` names, for each
  listed assumption, the Lean module and law that govern it and what
  discharges it (`OAK-D0103` → `Oak.BoundedLoop`, `OAK-B0110` → `Oak.Unsafe`,
  ...). `:lean <file.lean>` goes one step further and **states** every
  listed open assumption as a named `Prop` definition over the formal models, so the REPL is
  the front end of a proof exchange with Lean:
  - an unbounded loop (`OAK-D0103`) is translated into `Oak.Loops` — the
    guard, each assigned variable's representation (`u8..i64`, `Bool`), the
    body as one simultaneous assignment plus an ordered list of array
    writes, obtained by symbolically executing the sequential Oak body — and
    the proposition is its termination from every state
    (`Oak.Loops.Terminates`); it supplies no proof. A valid claim can be
    discharged by a ranking function through
    `Oak.Loops.ranking_terminates`. The fragment is integer and Boolean
    locals, arithmetic (wrapped at every operation, as Oak's total
    fixed-width arithmetic is), comparison, connectives, `?` conditionals,
    assignments, loop-local declarations (substituted where read, never part
    of the state), array reads and writes (the state carries a memory; a
    read sees the iteration's earlier writes; each write stores the
    pre-iteration index and value in program order), explicit narrowing
    (`u8_trunc_u32`, `_bits_`), records (flattened: a record-typed local or
    parameter is one variable per scalar leaf `p.v`, `q.p.k`, an array of
    records one memory per leaf `cs.v`, and record literals, whole-record
    copies, field stores, and record arguments expand per leaf; the Lean
    semantics sees only scalars), sum types (flattened the same way: a
    `tag` leaf in declaration order plus each constructor's payload leaves
    under its name; a constructor sets the tag and its payload and zeroes
    the unobservable rest; a match is the nested conditional on the tag
    with the last arm as the checker-guaranteed default, and a payload
    binding is a local over the payload leaves), and calls: an
    expression-bodied,
    non-recursive, non-generic callee whose body is in the fragment is
    inlined, and any other callee is an uninterpreted function of the
    statement (`Oak.Loops.Funs`, the parameter `F` the programmer constrains
    with hypotheses). A loop outside the fragment (a nested loop, a
    record-valued call, an unknown representation) is reported as
    untranslatable, never approximated;
  - a tail-only cycle (`OAK-D0102`) is stated over `Oak.Discipline.Ranked`
    with the cycle's call edges, and emitted **proved** by the compiler's own
    constant rank certificate;
  - an admitted writable-disjointness assumption (`OAK-B0110`) is stated
    over `Oak.Regions.Disjoint`; when both regions were known the statement
    is decided, so an assumption that is in fact false (`span(&buf)` twice)
    is emitted as its refutation, and symbolic regions become variables.
  `spec/lean/Oak/SessionObligations.lean` is the emitted file for the
  example session of `repl/lean_test.go` (regenerated by the test, checked by
  the Lean CI job). `Oak/SessionObligationsProved.lean` proves exactly two
  named propositions (`loop` and `countdown`) by ranking functions.
  `Oak/SessionObligationsRefuted.lean` proves the other three universal
  propositions false: `fill` admits a guarded fixed point for an unrestricted
  callee; `walk` and `drive` admit a state with an unrepresentable `u32` bound.
  Those latter witnesses do not establish divergence of initialized Oak
  programs. Replacement contracts require justified reachable-state and callee
  premises and their own proofs. All five original statements remain visible;
  a proposition definition is not a proof, and the emitter labels it open.
  Symbolic region claims and extracted operator laws use the same representation.
  Untranslatable loops or laws remain explicitly listed as unsupported open
  obligations; no approximate proposition or proof is fabricated.
  CI checks the two proofs and three refutations use only standard logical
  axioms and that no imported Oak theorem depends on `sorryAx`.
  None of this proves the Go translator correct for arbitrary programs, or
  extends the total loop model to traps, divergent/effectful calls, ISA or loaders.
  This is the programmer's half of the exchange. `:lean check [file]` closes the loop inside the session:
  the REPL writes the statements and runs the repository's Lean toolchain
  on them (`lake env lean --json`, from the `spec/lean` directory found
  above the working directory or named by `$OAK_LEAN_DIR`, with a fixed
  argument list and no shell), then inspects transitive axiom dependencies.
  **proved** means the checked proof uses only the standard logical axioms
  (`propext`, `Classical.choice`, `Quot.sound`), or none. **sorry** means an
  explicit open proposition or a proof depending transitively on `sorryAx`.
  **native** identifies native evaluation assumptions (`native_decide` or
  `bv_decide`); **conditional** identifies non-propositional parameters;
  **assumed** identifies other propositional axioms. The report lists every
  dependency, including mixed categories. **error** means elaboration or
  inspection failed; an error anywhere prevents a successful file verdict.
  A false claim is not automatically detected: it may remain open until a
  refutation is provided. Without `lake` the command explains how to check
  by hand. The REPL records claims and reports Lean's evidence; it does not
  turn a claim definition or an imported admission into proof authority.
- **FFI/SIMD (`92-ffi.md`, `93-simd.md`).** `c`, `arm64`, and `simd` remain
  compiler-known libraries, not packages; an import alias may not reuse their
  names.
- **Diagnostics (`15-diagnostics.md`).** Internal names never reach the
  programmer: rendered diagnostics demangle them to `path.name`.

## 11. Direction (not part of v1)

- **A lock file** (the manifests alone already make selection
  reproducible).
- **A full Oak semantics in Lean.** `:lean <file>` states obligations over
  the loop fragment of `Oak.Loops`, the call graph of `Oak.Discipline`, and
  the regions of `Oak.Regions`; loops that call functions, index arrays, or
  declare locals need the larger semantics before they can be stated.

## 12. Required laws

- An open import is rejected exactly when one of its exports is already
  bound; an accepted open binds exactly the exports, none previously bound;
  adding exports never changes a binding (`Oak.Modules.OpenImports`).
- A nested module resolves to its parent's module unless a module path
  equals the nested path (`Oak.Modules.NestedPaths.moduleOf_nested`).

- `escape` is injective and never yields adjacent underscores; `mangle`
  decodes to exactly its package path and declaration name; every internal
  name is reserved.
- Kahn ordering places every package after its imports; placed and stuck
  packages partition the input; in a closed graph every stuck package imports
  a stuck package.
- A qualified reference never resolves to a private declaration; a sealed
  import exposes only signature members and never widens the unsealed import;
  every exported declaration is reachable unsealed.
- Opaque projection is admitted exactly inside the declaring package.
- Version selection satisfies every requirement, is the least such version,
  and is one of the requirements.
- The set of legal local names in a package is a function of that package's
  declarations and imports alone; in particular it does not change when a
  different package becomes the build root (section 7, "Scope is per
  package"). Checked by executable tests (`compiler/e2e_ml_feedback_test.go`),
  not yet modeled in Lean.

These laws are mechanically checked in Lean (`spec/lean/Oak/Modules.lean`),
except the scoping law, whose formal model is a recorded gap.
`spec/lean/Oak/ModulesRefinement.lean` states the correspondence in
refinement form: `lookup` resolves exactly the abstractly reachable members
(`lookup_iff_reachable`), a complete Kahn run is a valid compile order and a
stuck set is a cycle witness (`order_complete_refines`,
`order_stuck_refines`), decoding is a left inverse of mangling and user
identifiers are never internal names (`naming_refines`,
`user_identifier_not_internal`), and `select` yields exactly the abstract
minimal version (`select_iff_minimal`). The Go procedures (`modules/`) are
maintained as line-for-line transliterations of the Lean definitions and
tested against the same laws, including a randomized injectivity witness.
**R is scoped to these pure decision procedures**, not to the loader's
filesystem traversal, syntax rewriting, or diagnostics.
