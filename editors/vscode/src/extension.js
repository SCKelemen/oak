// The Oak VS Code extension: syntax highlighting comes from the TextMate
// grammars in ../syntaxes; language intelligence comes from `oak lsp --stdio`
// (docs/spec/115-tooling.md), spawned over stdio with a fixed argument list.
const vscode = require("vscode");
const { LanguageClient } = require("vscode-languageclient/node");

let client;

function buildClient() {
  const config = vscode.workspace.getConfiguration("oak");
  const command = config.get("serverPath", "oak");
  const serverOptions = {
    command,
    args: ["lsp", "--stdio"],
  };
  const clientOptions = {
    documentSelector: [{ scheme: "file", language: "oak" }],
    synchronize: {
      fileEvents: [
        vscode.workspace.createFileSystemWatcher("**/*.{oak,oakasm}"),
        vscode.workspace.createFileSystemWatcher("**/oak.mod"),
      ],
    },
  };
  return new LanguageClient("oak", "Oak language server", serverOptions, clientOptions);
}

async function startClient() {
  if (!vscode.workspace.isTrusted) {
    return;
  }
  client = buildClient();
  try {
    await client.start();
  } catch (err) {
    vscode.window.showErrorMessage(`Oak language server failed to start: ${err && err.message ? err.message : err}`);
  }
}

async function restartClient() {
  if (client) {
    const old = client;
    client = undefined;
    try {
      await old.stop();
    } catch (_) {}
  }
  await startClient();
}

function activate(context) {
  context.subscriptions.push({
    dispose() {
      if (client) {
        const running = client;
        client = undefined;
        running.stop().catch(() => {});
      }
    },
  });

  context.subscriptions.push(
    vscode.commands.registerCommand("oak.restartServer", () => restartClient()),
    vscode.commands.registerCommand("oak.proveActiveFile", async () => {
      const editor = vscode.window.activeTextEditor;
      if (!editor || editor.document.languageId !== "oak") {
        return;
      }
      if (!client) {
        vscode.window.showWarningMessage("Oak language server is not running.");
        return;
      }
      await vscode.commands.executeCommand("oak.proveFile", editor.document.uri.toString());
    }),
    vscode.workspace.onDidChangeConfiguration((event) => {
      if (event.affectsConfiguration("oak.serverPath")) {
        restartClient();
      }
    }),
    vscode.workspace.onDidGrantWorkspaceTrust(() => {
      if (!client) {
        startClient();
      }
    })
  );

  startClient();
}

function deactivate() {
  if (!client) {
    return undefined;
  }
  const running = client;
  client = undefined;
  return running.stop();
}

module.exports = { activate, deactivate };
