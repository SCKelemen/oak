# 1. First Program

An Oak executable starts at a top-level function named `main: (): i32`. Its
return value is the process exit status.

## A minimal program

Save this as `demo.oak`:

```oak
twice: (value: i32): i32 = value + value

main: (): i32 {
  answer: i32 = twice(21)
  answer == 42 ? 0 | 1
}
```

Every declaration uses `name: Type = value` (or a brace block body `{ ... }`
for a function). There is no `fn` keyword on ordinary declarations and no
`if`/`else` — conditionals use `condition ? then_branch | else_branch`, and
the final expression of a block is its value.

This program prints nothing and exits with status `0` because `answer == 42`.

## Printing to standard output

Core Oak has no ambient `print` builtin. Writing to standard output is an
explicit host effect (`Host.Write`) provided by the `host` standard library
package:

```oak
import("host")

main: (): i32 {
  _ = host.host_write_all(host.host_stdout(), text_literal("hello, world\n"))
  0
}
```

Three details are already visible here:

- Imports sit at the top of the file before any declaration and are qualified
  by default (`host.host_write_all`, `host.host_stdout`).
- `text_literal("hello, world\n")` produces a static read-only byte view
  (`[]u8`) with no allocation.
- `host.host_write_all` returns a `Bool`; `_ = ...` explicitly discards a
  non-unit result.

## Essential CLI commands

Run, build, inspect generated C, vet, format, or start an interactive session
from the command line:

```sh
# Compile to a temporary directory and execute (arguments after `--` go to the program).
oak run hello.oak
oak run hello.oak -- --verbose

# Build an executable or inspect the generated C99 translation unit.
oak build -o build/hello hello.oak
oak build --emit-c -o build/hello.c hello.oak

# Run type, borrow, effect, discipline, and layout checks without codegen.
oak vet hello.oak

# Canonicalize whitespace (parse-preserving: never alters AST or layout indentation).
oak fmt -l hello.oak
oak fmt -w hello.oak

# Start the interactive REPL (same compiler gates as oak build).
oak repl
```

What each tool guarantees:

| Command | Role |
| --- | --- |
| `oak run` | Builds into a private scratch directory, executes with inherited stdio, and returns the program's exit status. |
| `oak build` | Produces an executable (or C with `--emit-c`, a C header with `--header`, or native binaries with `--native` / `--verified`). |
| `oak vet` | Runs every semantic gate plus backend layout/lowering checks and lists recorded assumptions (unsafe contracts, unbounded loops). |
| `oak fmt` | Normalizes line endings, trailing spaces, blank-line runs, and final newline; refuses to rewrite if the AST changes. |
| `oak repl` | Evaluates expressions and statements interactively; supports `:typeof(expr)`, `:strict`, `:obligations`, and `:reset`. |

## Single file vs package directory

`oak build`, `oak run`, and `oak vet` accept either a single `.oak` file or a
package directory.

- **Single file:** may omit `package main` (it defaults to `package main`).
  Importing standard library packages such as `import("host")` or
  `import("bytes")` works immediately; sibling `.oak` files in the same
  directory are not included.
- **Package directory:** every `.oak` file in the directory shares the same
  `package <name>` clause and compiles together as one package scope. Imports
  of other local packages resolve through the enclosing `oak.mod` manifest
  ([Chapter 9](09-modules-and-packages.md)).

Nothing executes at file top level: top-level items are declarations, constant
static bindings, and `static_assert` claims. Placing a bare statement at top
level is a syntax error (`OAK-P1007`).

Here is a single-file `package main` program using the `bytes` standard library
package:

```oak
package main

import("bytes")

main: (): i32 {
  greeting: []u8 = str_bytes("hello, oak")
  prefix: []u8 = str_bytes("hello")
  bytes.has_prefix(greeting, prefix) ? 0 | 1
}
```

---

Next: [Chapter 2: Values and Integers](02-values-and-integers.md) ·
[Tour Index](README.md)
