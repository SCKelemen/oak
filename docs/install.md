# Installing Oak

This guide covers installing Oak from a prebuilt release archive or building
it from source, configuring optional cross-compilation and verification
toolchains, and running your first program, test, and theorem proof.

For the full capability and verification matrix across targets, see
[target support](targets.md).

## 1. Prebuilt release archives

Release archives are published on GitHub Releases for `darwin/arm64` (Apple
Silicon macOS) and `linux/arm64`. Each archive contains:

- `oak` — the compiler, module manager, test runner, prover driver, REPL, and
  language server in one binary
- `oak-libs/<os>/arm64/` — the host networking SDK archive (`liboaknet.a`)
- `solver.wasm` — the bundled WASI bit-level proof solver (`oak prove --solver wasm`)
- `THIRD-PARTY-NOTICES.txt`, `UNICODE-LICENSE.txt`, and `licenses/`

### Download and verify checksums

Download `SHA256SUMS` and the archive for your host into the same directory,
then verify the digest before extracting (exact check from
[docs/RELEASING.md](RELEASING.md)):

**macOS (`darwin/arm64`):**

```sh
archive=oak-v0.1.0-darwin-arm64.tar.gz
awk -v file="$archive" '$2 == file { print; found++ } END { exit found != 1 }' SHA256SUMS > expected
shasum -a 256 -c expected
tar -xzf "$archive"
```

**Linux (`linux/arm64`):**

```sh
archive=oak-v0.1.0-linux-arm64.tar.gz
awk -v file="$archive" '$2 == file { print; found++ } END { exit found != 1 }' SHA256SUMS > expected
sha256sum -c expected
tar -xzf "$archive"
```

Keep `oak`, `oak-libs/`, and `solver.wasm` together in the extracted directory
(for example `$HOME/.local/oak`) and place that directory — or a symlink to
`oak` — on your `PATH`:

```sh
mkdir -p "$HOME/.local/oak"
tar -xzf "$archive" -C "$HOME/.local/oak" --strip-components=1
export PATH="$HOME/.local/oak:$PATH"
```

Confirm the installation:

```sh
oak version
oak env
```

## 2. Upgrading

Replace a prebuilt installation **as a whole extracted directory**, not by
copying a new `oak` over the old one: `oak`, `oak-libs/`, and `solver.wasm`
are built and verified together and must come from the same release.

1. Download the new archive and `SHA256SUMS`, then verify the checksum as in
   [section 1](#1-prebuilt-release-archives).
2. Extract the new release beside the old one and point `PATH` (or your
   symlink to `oak`) at it:

   ```sh
   mkdir -p "$HOME/.local/oak-new"
   tar -xzf "$archive" -C "$HOME/.local/oak-new" --strip-components=1
   export PATH="$HOME/.local/oak-new:$PATH"
   ```

3. Verify the upgrade, then remove the previous extracted directory:

   ```sh
   oak version
   ```

## 3. Building from source

### Prerequisites

- **Go 1.27.1** (exact toolchain pinned in `go.mod`)
- **Host C compiler (`cc`)** for the default C executable backend:
  - **macOS:** Xcode Command Line Tools (`xcode-select --install`)
  - **Linux (Debian/Ubuntu):** `sudo apt install build-essential` (or `clang`)
  - **Linux (Fedora/RHEL):** `sudo dnf install gcc` (or `clang`)

### Build the `oak` binary

```sh
git clone --branch specification https://github.com/SCKelemen/oak.git
cd oak
go build -o build/oak .
./build/oak version
./build/oak env
```

To install `oak` into your Go binary directory (`$(go env GOPATH)/bin`):

```sh
go install .
```

To install Oak programs compiled with `oak install`, add `$OAKBIN` (default
`$HOME/.oak/bin`) to your `PATH`:

```sh
export PATH="$HOME/.oak/bin:$PATH"
```

## 4. Optional toolchains

Oak works offline out of the box for local builds, tests, and native ARM64/RV64
builds (`--link oak` and `--verified` require neither a C compiler nor a system
linker for supported programs). Install optional tools only for the targets or
verification paths you use:

| Workflow | Required tool(s) | Notes |
| --- | --- | --- |
| Default C executables (`oak build`, `oak run`, `oak test`) | Host `cc` (`clang` or `gcc`) | Override with `OAK_CC` and `OAK_CFLAGS` |
| Native ARM64 / RV64 closed executables (`--link oak`, `--verified`) | None | Built-in Oak assembler and linker produce static Linux ELF64 or ad-hoc signed `darwin/arm64` Mach-O |
| Core WebAssembly (`--target core/wasm32`) | None to emit; a Wasm engine to execute | Experimental direct scalar Wasm emission; no WASI imports |
| WASI preview 1 (`--target wasip1/wasm32`) | **Zig** (`zig cc`) or **Clang + wasi-libc sysroot** (`OAK_SYSROOT`), plus **Wasmtime** (`wasmtime`) to run | `oak run --target wasip1/wasm32` and `oak test --target wasip1/wasm32` execute modules under Wasmtime |
| Cross-compiling C targets (`linux/arm64`, `linux/riscv64`, `linux/amd64`, `freestanding/arm`, `freestanding/riscv32`) | **Zig** (`zig cc`), **Clang** with `OAK_SYSROOT`, or a **GNU cross compiler** (e.g. `aarch64-linux-gnu-gcc`, `riscv64-linux-gnu-gcc`, `arm-none-eabi-gcc`) | Select explicitly with `OAK_CC` or let Oak auto-discover |
| Running foreign Linux targets (`oak run --target linux/<arch>`) | **QEMU user-mode** (`qemu-aarch64`, `qemu-riscv64`) | Override with `OAK_EMULATOR` and `OAK_EMULATOR_ARGS` |
| Lean proof checking (`oak prove --lean out.lean --check`, REPL `:lean check`) | **Lean 4** (`elan` / `lean` / `lake`) matching `spec/lean/lean-toolchain` | Build the spec library once with `(cd spec/lean && lake build)` |
| External SAT certificate rung (`oak prove --solver sat`) | External LRAT-producing SAT solver (`cadical`, `kissat`) on `PATH` | Override executable name with `OAK_SAT_SOLVER` |
| Protocol TLC refinement (`oak protocol --conform --tlc`) | Java + TLA+ tools (`tlc`) | Required only when checking refinement with TLC |
| Networking SDK (`net/http`, `net/grpc`, `net/tcp`, `net/udp`, `net/quic`) | Host `cc` + cgo-enabled Go build | Built automatically into release archives, or locally with `make -C lib/net` |

### Setting up the WASI toolchain (`wasip1/wasm32`)

The simplest way to build and run WASI modules is Zig plus Wasmtime:

1. Install [Zig](https://ziglang.org/download/) so `zig` is on `PATH`. Oak
   automatically selects `zig cc --target=wasm32-wasi` when `OAK_CC` is unset.
   Alternatively, install a WASI SDK and point `OAK_CC` / `OAK_SYSROOT` at its
   `clang` and `wasi-libc` sysroot.
2. Install [Wasmtime](https://wasmtime.dev/) so `wasmtime` is on `PATH`.
3. Verify with:

```sh
oak build --target wasip1/wasm32 -o hello.wasm hello.oak
oak run --target wasip1/wasm32 hello.oak
```

## 5. Shell completion and editor integration

### Shell completion

Oak generates dynamic completion scripts directly from the installed binary:

```sh
# bash (3.2+)
eval "$(oak autocomplete bash)"

# zsh (after compinit)
source <(oak autocomplete zsh)

# fish
oak autocomplete fish | source
```

See `oak autocomplete --help` for persistent installation paths and PowerShell
setup.

### Editors and LSP

The `oak lsp` subcommand runs Oak's Language Server Protocol server over stdio
(`oak lsp --stdio`). For VS Code (with bundled TextMate grammars and CodeLens
proof actions), Neovim, Helix, Zed, and Emacs configuration, see
[docs/editors.md](editors.md).

## 6. First steps: run, test, and prove

### Your first program

Create `hello.oak`:

```oak
import("host")

main: (): i32 {
  _ = host.host_write_all(host.host_stdout(), text_literal("hello, world\n"))
  0
}
```

Run it directly, or compile an executable:

```sh
oak run hello.oak
oak build -o hello hello.oak
./hello
```

### Your first test

Create a package directory `firstpkg/` with `math.oak` and `math_test.oak`:

`firstpkg/math.oak`:

```oak
package firstpkg

pub double: (x: i32): i32 = x + x
```

`firstpkg/math_test.oak`:

```oak
package firstpkg

test_double: (): () {
  assert(double(21) == 42)
}
```

Run the test suite:

```sh
oak test ./firstpkg
```

### Your first theorem proof

Create `laws.oak`:

```oak
add_commutes: theorem (x: u32, y: u32) { x + y == y + x }
```

Discharge it with `oak prove`:

```sh
oak prove laws.oak
```

`oak prove` exits `0` when every theorem is decided, or `1` if any theorem is
refuted (with a concrete counterexample) or open.

## 7. Next steps

- [Tour of Oak](tour/README.md) — 12-chapter hands-on language guide (every
  example compiled and checked in CI)
- [Proving with Oak](proving/README.md) — theorems, protocols, the solver
  ladder, Lean projection, and `--verified` builds
- [CLI manual](cli/README.md) — complete command, flag, environment variable,
  and exit-code reference
- [Language specification](spec/README.md) and [Glossary](spec/GLOSSARY.md)

## 8. Uninstalling

1. Clear Oak's caches before removing the binary:

   ```sh
   oak clean --cache
   # Also remove downloaded third-party modules if OAKMODCACHE is set:
   oak clean --modcache
   ```

2. Remove the `oak` binary (and extracted archive directory or `$(go env GOPATH)/bin/oak`).
3. Optionally remove executables installed by `oak install` under `$OAKBIN`
   (default `$HOME/.oak/bin`).
