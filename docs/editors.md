# Editor Setup for Oak

`oak lsp --stdio` speaks the standard Language Server Protocol over stdio
(`docs/spec/115-tooling.md` §5), so any LSP-capable editor can connect directly
without plugins beyond a thin launch configuration.

Make sure `oak` is installed and on your `PATH`:

```sh
oak version
oak lsp --help
```

## Visual Studio Code & Cursor

The extension lives in `editors/vscode/`:

```sh
cd editors/vscode
npm install
npx vsce package
code --install-extension oak-language-0.1.0.vsix
```

Configure the binary path in User Settings if `oak` is not on `PATH`:

```json
{
  "oak.serverPath": "/path/to/oak"
}
```

Commands:
- **Oak: Prove Theorems in Active File** (`oak.proveActiveFile`)
- **Oak: Restart Language Server** (`oak.restartServer`)

## Neovim (0.11+ built-in `vim.lsp.config`)

```lua
vim.filetype.add({
  extension = { oak = "oak", oakasm = "oak-asm" },
  filename = { ["oak.mod"] = "oak-mod" },
})

vim.lsp.config("oak", {
  cmd = { "oak", "lsp", "--stdio" },
  filetypes = { "oak" },
  root_markers = { "oak.mod", ".git" },
})
vim.lsp.enable("oak")
```

For Neovim 0.10 with `nvim-lspconfig`:

```lua
local configs = require("lspconfig.configs")
if not configs.oak then
  configs.oak = {
    default_config = {
      cmd = { "oak", "lsp", "--stdio" },
      filetypes = { "oak" },
      root_dir = require("lspconfig.util").root_pattern("oak.mod", ".git"),
    },
  }
end
require("lspconfig").oak.setup({})
```

## Helix (`~/.config/helix/languages.toml`)

```toml
[language-server.oak-lsp]
command = "oak"
args = ["lsp", "--stdio"]

[[language]]
name = "oak"
scope = "source.oak"
file-types = ["oak"]
roots = ["oak.mod"]
comment-token = "//"
block-comment-tokens = { start = "/*", end = "*/" }
indent = { tab-width = 2, unit = "  " }
language-servers = ["oak-lsp"]
```

## Zed (`~/.config/zed/settings.json`)

```json
{
  "lsp": {
    "oak": {
      "binary": {
        "path": "oak",
        "arguments": ["lsp", "--stdio"]
      }
    }
  }
}
```

## Emacs (`eglot`)

```elisp
(with-eval-after-load 'eglot
  (add-to-list 'eglot-server-programs
               '(oak-mode . ("oak" "lsp" "--stdio"))))
```
