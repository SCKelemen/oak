# Oak for Visual Studio Code & Cursor

Syntax highlighting for `.oak`, `oak.mod`, and `.oakasm` files, plus the Oak
language server (`oak lsp --stdio`) for live diagnostics, typed hover, go to
definition, completion, document formatting, document symbols, semantic
highlighting, and theorem proof lenses.

## Requirements

- The `oak` executable on your `PATH`, or configured via `oak.serverPath` in
  User Settings.
- Syntax highlighting works in Restricted Mode; running `oak lsp --stdio`
  requires a trusted workspace.

## Settings

| Setting | Default | Scope / Values | Description |
| --- | --- | --- | --- |
| `oak.serverPath` | `"oak"` | `machine-overridable` (restricted in untrusted workspaces) | Path to the `oak` executable; the extension runs `oak lsp --stdio`. |
| `oak.trace.server` | `"off"` | `"off"`, `"messages"`, `"verbose"` | Trace LSP communication with the Oak language server. |

## Commands

- **Oak: Prove Theorems in Active File** (`oak.proveActiveFile`) — runs the
  language server's `oak.proveFile` command on the active `.oak` file.
- **Oak: Restart Language Server** (`oak.restartServer`) — stops and restarts
  `oak lsp --stdio` (also triggered automatically when `oak.serverPath` changes).

Theorem and protocol CodeLenses invoke the language server's `oak.proveTheorem`
and `oak.proveFile` commands directly.

## Offline verification and packaging

Verify the manifest, grammars, language configuration, README alignment, and
extension activation wiring offline (requires only Node.js):

```sh
cd editors/vscode
npm run verify
npm test
```

Package a `.vsix` archive for local install:

```sh
cd editors/vscode
npm install
npm run package           # runs verify + test, then produces oak-language-0.1.0.vsix
code --install-extension oak-language-0.1.0.vsix
```

Or open this folder in VS Code / Cursor and press F5 to launch an Extension
Development Host.
