// The Oak VS Code extension: syntax highlighting comes from the TextMate
// grammars in ../syntaxes; language intelligence comes from `oak lsp --stdio`
// (docs/spec/115-tooling.md), spawned over stdio with a fixed argument list.
const vscode = require("vscode");
const { LanguageClient } = require("vscode-languageclient/node");

let client;
let clientWatchers = [];

function disposeWatchers(watchers) {
  for (const watcher of watchers) {
    if (watcher && typeof watcher.dispose === "function") {
      watcher.dispose();
    }
  }
}

function buildClient() {
  const config = vscode.workspace.getConfiguration("oak");
  const command = config.get("serverPath", "oak");
  const serverOptions = {
    command,
    args: ["lsp", "--stdio"],
  };
  const watchers = [
    vscode.workspace.createFileSystemWatcher("**/*.{oak,oakasm}"),
    vscode.workspace.createFileSystemWatcher("**/oak.mod"),
  ];
  const clientOptions = {
    documentSelector: [{ scheme: "file", language: "oak" }],
    synchronize: {
      fileEvents: watchers,
    },
  };
  return {
    client: new LanguageClient("oak", "Oak language server", serverOptions, clientOptions),
    watchers,
  };
}

function stopRunningClient() {
  const running = client;
  const watchers = clientWatchers;
  client = undefined;
  clientWatchers = [];
  disposeWatchers(watchers);
  if (!running) {
    return undefined;
  }
  return running.stop();
}

async function startClient() {
  if (!vscode.workspace.isTrusted) {
    return;
  }
  const built = buildClient();
  client = built.client;
  clientWatchers = built.watchers;
  try {
    await built.client.start();
  } catch (err) {
    if (client === built.client) {
      client = undefined;
      clientWatchers = [];
    }
    disposeWatchers(built.watchers);
    vscode.window.showErrorMessage(`Oak language server failed to start: ${err && err.message ? err.message : err}`);
  }
}

async function restartClient() {
  try {
    await stopRunningClient();
  } catch (_) {}
  await startClient();
}

function activate(context) {
  context.subscriptions.push({
    dispose() {
      const stopping = stopRunningClient();
      if (stopping && typeof stopping.catch === "function") {
        stopping.catch(() => {});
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
  return stopRunningClient();
}

module.exports = { activate, deactivate };
