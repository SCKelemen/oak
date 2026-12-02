"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const Module = require("node:module");
const path = require("node:path");
const { afterEach, describe, it } = require("node:test");

const extensionPath = path.resolve(__dirname, "..", "src", "extension.js");
const manifestPath = path.resolve(__dirname, "..", "package.json");
const originalLoad = Module._load;

function createHarness({ isTrusted = true, serverPath = "oak", startError = null } = {}) {
  let trusted = isTrusted;
  let configuredServerPath = serverPath;
  let nextStartError = startError;

  const registeredCommands = new Map();
  const executedCommands = [];
  const configListeners = [];
  const trustListeners = [];
  const createdWatchers = [];
  const clients = [];
  const errorMessages = [];
  const warningMessages = [];
  let activeTextEditor = undefined;

  const vscodeMock = {
    workspace: {
      get isTrusted() {
        return trusted;
      },
      getConfiguration(section) {
        assert.equal(section, "oak");
        return {
          get(key, fallback) {
            if (key === "serverPath") {
              return configuredServerPath !== undefined ? configuredServerPath : fallback;
            }
            return fallback;
          },
        };
      },
      createFileSystemWatcher(glob) {
        const watcher = {
          glob,
          disposed: false,
          dispose() {
            this.disposed = true;
          },
        };
        createdWatchers.push(watcher);
        return watcher;
      },
      onDidChangeConfiguration(listener) {
        configListeners.push(listener);
        return { dispose() {} };
      },
      onDidGrantWorkspaceTrust(listener) {
        trustListeners.push(listener);
        return { dispose() {} };
      },
    },
    commands: {
      registerCommand(name, handler) {
        assert.ok(!registeredCommands.has(name), `duplicate command registration: ${name}`);
        registeredCommands.set(name, handler);
        return {
          dispose() {
            registeredCommands.delete(name);
          },
        };
      },
      async executeCommand(name, ...args) {
        executedCommands.push({ name, args });
      },
    },
    window: {
      get activeTextEditor() {
        return activeTextEditor;
      },
      showErrorMessage(msg) {
        errorMessages.push(msg);
      },
      showWarningMessage(msg) {
        warningMessages.push(msg);
      },
    },
  };

  class MockLanguageClient {
    constructor(id, name, serverOptions, clientOptions) {
      this.id = id;
      this.name = name;
      this.serverOptions = serverOptions;
      this.clientOptions = clientOptions;
      this.started = 0;
      this.stopped = 0;
      clients.push(this);
    }

    async start() {
      this.started++;
      if (nextStartError) {
        const err = nextStartError;
        nextStartError = null;
        throw err;
      }
    }

    async stop() {
      this.stopped++;
    }
  }

  Module._load = function mockedLoad(request, parent, isMain) {
    if (request === "vscode") return vscodeMock;
    if (request === "vscode-languageclient/node") return { LanguageClient: MockLanguageClient };
    return originalLoad.call(this, request, parent, isMain);
  };

  delete require.cache[extensionPath];
  const ext = require(extensionPath);
  const context = { subscriptions: [] };

  return {
    ext,
    context,
    registeredCommands,
    executedCommands,
    createdWatchers,
    clients,
    errorMessages,
    warningMessages,
    setTrusted(value) {
      trusted = value;
    },
    setServerPath(value) {
      configuredServerPath = value;
    },
    setNextStartError(err) {
      nextStartError = err;
    },
    setActiveTextEditor(editor) {
      activeTextEditor = editor;
    },
    fireConfigChange(changedKey) {
      for (const listener of configListeners) {
        listener({
          affectsConfiguration(key) {
            return key === changedKey;
          },
        });
      }
    },
    fireGrantWorkspaceTrust() {
      trusted = true;
      for (const listener of trustListeners) {
        listener();
      }
    },
  };
}

function flushMicrotasks() {
  return new Promise((resolve) => setImmediate(resolve));
}

afterEach(() => {
  Module._load = originalLoad;
  delete require.cache[extensionPath];
});

describe("Oak VS Code extension", () => {
  it("activates in a trusted workspace with exact manifest commands and stdio LSP client", async () => {
    const manifest = JSON.parse(fs.readFileSync(manifestPath, "utf8"));
    const expectedCommands = manifest.contributes.commands.map((c) => c.command).sort();

    const h = createHarness({ isTrusted: true, serverPath: "/opt/oak/bin/oak" });
    h.ext.activate(h.context);
    await flushMicrotasks();

    assert.deepEqual([...h.registeredCommands.keys()].sort(), expectedCommands);
    for (const sub of h.context.subscriptions) {
      assert.equal(typeof sub.dispose, "function", "every subscription must be a Disposable");
    }

    assert.equal(h.clients.length, 1);
    const client = h.clients[0];
    assert.equal(client.id, "oak");
    assert.deepEqual(client.serverOptions, {
      command: "/opt/oak/bin/oak",
      args: ["lsp", "--stdio"],
    });
    assert.deepEqual(client.clientOptions.documentSelector, [{ scheme: "file", language: "oak" }]);
    assert.deepEqual(
      h.createdWatchers.map((w) => w.glob),
      ["**/*.{oak,oakasm}", "**/oak.mod"]
    );
    assert.equal(client.started, 1);
    assert.equal(client.stopped, 0);

    await h.ext.deactivate();
    assert.equal(client.stopped, 1);
    assert.ok(h.createdWatchers.every((w) => w.disposed));
    assert.equal(h.ext.deactivate(), undefined);
  });

  it("stays idle in Restricted Mode until workspace trust is granted", async () => {
    const h = createHarness({ isTrusted: false });
    h.ext.activate(h.context);
    await flushMicrotasks();

    assert.equal(h.clients.length, 0);
    h.setActiveTextEditor({
      document: { languageId: "oak", uri: { toString: () => "file:///tmp/main.oak" } },
    });
    await h.registeredCommands.get("oak.proveActiveFile")();
    assert.deepEqual(h.executedCommands, []);
    assert.deepEqual(h.warningMessages, ["Oak language server is not running."]);

    h.fireGrantWorkspaceTrust();
    await flushMicrotasks();
    assert.equal(h.clients.length, 1);
    assert.equal(h.clients[0].started, 1);

    await h.registeredCommands.get("oak.proveActiveFile")();
    assert.deepEqual(h.executedCommands, [
      { name: "oak.proveFile", args: ["file:///tmp/main.oak"] },
    ]);

    await h.ext.deactivate();
  });

  it("ignores non-oak active editors when invoking oak.proveActiveFile", async () => {
    const h = createHarness({ isTrusted: true });
    h.ext.activate(h.context);
    await flushMicrotasks();

    await h.registeredCommands.get("oak.proveActiveFile")();
    h.setActiveTextEditor({
      document: { languageId: "oak-mod", uri: { toString: () => "file:///tmp/oak.mod" } },
    });
    await h.registeredCommands.get("oak.proveActiveFile")();
    assert.deepEqual(h.executedCommands, []);
    assert.deepEqual(h.warningMessages, []);

    await h.ext.deactivate();
  });

  it("restarts the language server on oak.restartServer and oak.serverPath changes", async () => {
    const h = createHarness({ isTrusted: true, serverPath: "oak" });
    h.ext.activate(h.context);
    await flushMicrotasks();

    assert.equal(h.clients.length, 1);
    const firstClient = h.clients[0];
    const firstWatchers = [...h.createdWatchers];

    // Unrelated settings change must not restart.
    h.fireConfigChange("oak.trace.server");
    await flushMicrotasks();
    assert.equal(h.clients.length, 1);
    assert.equal(firstClient.stopped, 0);

    // Changing oak.serverPath restarts with the new executable and disposes old watchers.
    h.setServerPath("/custom/oak");
    h.fireConfigChange("oak.serverPath");
    await flushMicrotasks();
    assert.equal(firstClient.stopped, 1);
    assert.ok(firstWatchers.every((w) => w.disposed));
    assert.equal(h.clients.length, 2);
    assert.equal(h.clients[1].serverOptions.command, "/custom/oak");
    assert.equal(h.clients[1].started, 1);

    // Manual oak.restartServer stops client #2 and starts client #3.
    await h.registeredCommands.get("oak.restartServer")();
    assert.equal(h.clients[1].stopped, 1);
    assert.equal(h.clients.length, 3);
    assert.equal(h.clients[2].started, 1);

    await h.ext.deactivate();
  });

  it("clears client state and reports an error if client.start() fails", async () => {
    const h = createHarness({ isTrusted: true, startError: new Error("ENOENT oak") });
    h.ext.activate(h.context);
    await flushMicrotasks();

    assert.equal(h.errorMessages.length, 1);
    assert.match(h.errorMessages[0], /ENOENT oak/);
    assert.ok(h.createdWatchers.every((w) => w.disposed));

    h.setActiveTextEditor({
      document: { languageId: "oak", uri: { toString: () => "file:///tmp/main.oak" } },
    });
    await h.registeredCommands.get("oak.proveActiveFile")();
    assert.deepEqual(h.executedCommands, []);
    assert.deepEqual(h.warningMessages, ["Oak language server is not running."]);
  });

  it("stops the running client when subscriptions are disposed", async () => {
    const h = createHarness({ isTrusted: true });
    h.ext.activate(h.context);
    await flushMicrotasks();

    assert.equal(h.clients.length, 1);
    for (const sub of h.context.subscriptions) {
      sub.dispose();
    }
    assert.equal(h.clients[0].stopped, 1);
    assert.ok(h.createdWatchers.every((w) => w.disposed));
  });
});
