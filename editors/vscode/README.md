# Oak for Visual Studio Code & Cursor

Syntax highlighting for `.oak`, `oak.mod`, and `.oakasm` files, plus the Oak
language server (`oak lsp --stdio`) for live diagnostics, typed hover, go to
definition, completion, document formatting, document symbols, semantic
highlighting, and theorem proof lenses.

Requirements: the `oak` executable on your `PATH` (or set `oak.serverPath` in
User Settings; `oak.serverPath` is `machine-overridable` for workspace safety).
Syntax highlighting works in Restricted Mode; running `oak lsp` requires a
trusted workspace.

Development install:

```sh
cd editors/vscode
npm install
npx vsce package          # produces oak-language-0.1.0.vsix
code --install-extension oak-language-0.1.0.vsix
```

Or open this folder in VS Code / Cursor and press F5 to launch an Extension
Development Host.
