#!/usr/bin/env node
// Offline verification for the Oak VS Code extension (zero network, zero npm deps).
// Checks package.json manifest & security settings, TextMate grammars and regexes,
// language configurations, extension.js syntax & command wiring, README drift, and
// .vscodeignore packaging rules.
"use strict";

const assert = require("node:assert/strict");
const { execFileSync } = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");

const root = path.resolve(__dirname, "..");

function readText(relPath) {
  const full = path.join(root, relPath);
  assert.ok(fs.existsSync(full), `missing required file: ${relPath}`);
  return fs.readFileSync(full, "utf8");
}

function readJSON(relPath) {
  const raw = readText(relPath);
  try {
    return JSON.parse(raw);
  } catch (err) {
    assert.fail(`${relPath}: invalid JSON: ${err.message}`);
  }
}

function countCapturingGroups(pattern) {
  let count = 0;
  let inClass = false;
  let escaped = false;
  for (let i = 0; i < pattern.length; i++) {
    const ch = pattern[i];
    if (escaped) {
      escaped = false;
      continue;
    }
    if (ch === "\\") {
      escaped = true;
      continue;
    }
    if (inClass) {
      if (ch === "]") inClass = false;
      continue;
    }
    if (ch === "[") {
      inClass = true;
      continue;
    }
    if (ch === "(") {
      if (pattern[i + 1] === "?") {
        // Named capturing group (?<name>...) counts as a capture, whereas
        // (?:...), (?=...), (?!...), (?<=...), (?<!...) do not.
        if (pattern[i + 2] === "<" && pattern[i + 3] !== "=" && pattern[i + 3] !== "!") {
          count++;
        }
      } else {
        count++;
      }
    }
  }
  return count;
}

function checkRegex(pattern, loc) {
  assert.equal(typeof pattern, "string", `${loc}: expected regex string`);
  assert.ok(pattern.length > 0, `${loc}: empty regex pattern`);
  try {
    // Unicode mode enforces strict escape rules and validates \p{...} + lookaheads.
    new RegExp(pattern, "u");
  } catch (err) {
    assert.fail(`${loc}: invalid regex ${JSON.stringify(pattern)}: ${err.message}`);
  }
}

function checkCaptures(captures, pattern, loc) {
  if (!captures) return;
  assert.equal(typeof captures, "object", `${loc}: captures must be an object`);
  const maxGroup = countCapturingGroups(pattern);
  for (const [key, entry] of Object.entries(captures)) {
    assert.match(key, /^[0-9]+$/, `${loc}: capture key ${JSON.stringify(key)} must be a non-negative integer`);
    const groupIdx = Number(key);
    assert.ok(
      groupIdx <= maxGroup,
      `${loc}: capture group ${groupIdx} exceeds ${maxGroup} capturing group(s) in ${JSON.stringify(pattern)}`
    );
    assert.ok(entry && typeof entry === "object", `${loc}[${key}]: capture entry must be an object`);
    if (entry.name !== undefined) {
      assert.equal(typeof entry.name, "string", `${loc}[${key}].name must be a string`);
      assert.ok(entry.name.length > 0, `${loc}[${key}].name must be non-empty`);
    }
  }
}

function validateGrammarNode(node, repoKeys, loc) {
  if (Array.isArray(node)) {
    node.forEach((item, i) => validateGrammarNode(item, repoKeys, `${loc}[${i}]`));
    return;
  }
  if (!node || typeof node !== "object") return;

  if (typeof node.include === "string" && node.include.startsWith("#")) {
    const ref = node.include.slice(1);
    assert.ok(repoKeys.has(ref), `${loc}: include ${JSON.stringify(node.include)} not found in repository`);
  }
  if (node.match !== undefined) {
    checkRegex(node.match, `${loc}.match`);
    checkCaptures(node.captures, node.match, `${loc}.captures`);
  }
  if (node.begin !== undefined) {
    checkRegex(node.begin, `${loc}.begin`);
    checkCaptures(node.beginCaptures, node.begin, `${loc}.beginCaptures`);
  }
  if (node.end !== undefined) {
    checkRegex(node.end, `${loc}.end`);
    checkCaptures(node.endCaptures, node.end, `${loc}.endCaptures`);
  }
  if (node.while !== undefined) {
    checkRegex(node.while, `${loc}.while`);
    checkCaptures(node.whileCaptures, node.while, `${loc}.whileCaptures`);
  }
  if (Array.isArray(node.patterns)) {
    validateGrammarNode(node.patterns, repoKeys, `${loc}.patterns`);
  }
}

function validateManifest() {
  const pkg = readJSON("package.json");
  for (const field of ["name", "displayName", "description", "version", "publisher", "main"]) {
    assert.equal(typeof pkg[field], "string", `package.json.${field} must be a string`);
    assert.ok(pkg[field].length > 0, `package.json.${field} must be non-empty`);
  }
  assert.equal(pkg.license, undefined, "package.json must omit license (project policy)");
  assert.ok(pkg.engines && typeof pkg.engines.vscode === "string", "package.json missing engines.vscode");

  const untrusted = pkg.capabilities && pkg.capabilities.untrustedWorkspaces;
  assert.ok(untrusted, "package.json missing capabilities.untrustedWorkspaces");
  assert.equal(untrusted.supported, "limited", "untrustedWorkspaces.supported must be 'limited'");
  assert.ok(
    Array.isArray(untrusted.restrictedConfigurations) &&
      untrusted.restrictedConfigurations.includes("oak.serverPath"),
    "untrustedWorkspaces.restrictedConfigurations must include oak.serverPath"
  );

  const props = pkg.contributes && pkg.contributes.configuration && pkg.contributes.configuration.properties;
  assert.ok(props && props["oak.serverPath"], "package.json missing configuration property oak.serverPath");
  assert.equal(
    props["oak.serverPath"].scope,
    "machine-overridable",
    "oak.serverPath.scope must be 'machine-overridable'"
  );

  return pkg;
}

function validateLanguageConfigs(pkg) {
  const seenConfigs = new Set();
  const langIDs = new Set();
  for (const lang of pkg.contributes.languages || []) {
    langIDs.add(lang.id);
    if (lang.id === "oak") {
      assert.ok(
        !(lang.filenames || []).includes("oak.mod"),
        "oak.mod must use language id 'oak-mod', not 'oak'"
      );
    }
    assert.equal(typeof lang.configuration, "string", `language ${lang.id} missing configuration path`);
    seenConfigs.add(lang.configuration);
  }
  for (const want of ["oak", "oak-mod", "oak-asm"]) {
    assert.ok(langIDs.has(want), `package.json missing language id ${want}`);
  }

  for (const relCfg of seenConfigs) {
    const cfg = readJSON(relCfg);
    assert.ok(cfg.comments && typeof cfg.comments.lineComment === "string" && cfg.comments.lineComment.length > 0,
      `${relCfg}: missing comments.lineComment`);
    assert.ok(
      Array.isArray(cfg.comments.blockComment) &&
        cfg.comments.blockComment.length === 2 &&
        cfg.comments.blockComment[0] === "/*" &&
        cfg.comments.blockComment[1] === "*/",
      `${relCfg}: comments.blockComment must be ["/*", "*/"]`
    );
    for (const pairList of ["brackets", "surroundingPairs"]) {
      assert.ok(Array.isArray(cfg[pairList]) && cfg[pairList].length > 0, `${relCfg}: missing ${pairList}`);
      for (const pair of cfg[pairList]) {
        assert.ok(
          Array.isArray(pair) && pair.length === 2 && typeof pair[0] === "string" && typeof pair[1] === "string",
          `${relCfg}: invalid ${pairList} entry ${JSON.stringify(pair)}`
        );
      }
    }
    assert.ok(Array.isArray(cfg.autoClosingPairs) && cfg.autoClosingPairs.length > 0,
      `${relCfg}: missing autoClosingPairs`);
    for (const pair of cfg.autoClosingPairs) {
      assert.ok(
        pair && typeof pair.open === "string" && pair.open.length > 0 &&
          typeof pair.close === "string" && pair.close.length > 0,
        `${relCfg}: invalid autoClosingPairs entry ${JSON.stringify(pair)}`
      );
    }
    if (cfg.indentationRules) {
      for (const key of ["increaseIndentPattern", "decreaseIndentPattern"]) {
        if (cfg.indentationRules[key] !== undefined) {
          checkRegex(cfg.indentationRules[key], `${relCfg}.indentationRules.${key}`);
        }
      }
    }
  }
}

function validateGrammars(pkg) {
  const syntaxesDir = path.join(root, "syntaxes");
  const diskGrammars = new Set(
    fs.readdirSync(syntaxesDir)
      .filter((name) => name.endsWith(".tmLanguage.json"))
      .map((name) => path.posix.join("syntaxes", name))
  );
  const manifestGrammars = new Set();

  for (const g of pkg.contributes.grammars || []) {
    const normalized = path.posix.normalize(g.path.replace(/\\/g, "/"));
    manifestGrammars.add(normalized);
    const grammar = readJSON(normalized);
    assert.equal(grammar.scopeName, g.scopeName, `${normalized}: scopeName mismatch`);
    assert.ok(Array.isArray(grammar.patterns) && grammar.patterns.length > 0, `${normalized}: empty patterns`);
    const repoKeys = new Set(Object.keys(grammar.repository || {}));
    validateGrammarNode(grammar.patterns, repoKeys, `${normalized}.patterns`);
    for (const [name, rule] of Object.entries(grammar.repository || {})) {
      validateGrammarNode(rule, repoKeys, `${normalized}.repository.${name}`);
    }
  }

  for (const onDisk of diskGrammars) {
    assert.ok(manifestGrammars.has(onDisk), `unreferenced grammar on disk: ${onDisk}`);
  }
  for (const inManifest of manifestGrammars) {
    assert.ok(diskGrammars.has(inManifest), `missing grammar on disk: ${inManifest}`);
  }
}

function validateScriptsAndCommands(pkg) {
  const jsFiles = [];
  for (const dir of ["src", "scripts", "test"]) {
    const full = path.join(root, dir);
    if (!fs.existsSync(full)) continue;
    for (const entry of fs.readdirSync(full)) {
      if (entry.endsWith(".js")) {
        jsFiles.push(path.join(dir, entry));
      }
    }
  }
  assert.ok(jsFiles.length > 0, "no JS files found");
  for (const rel of jsFiles) {
    execFileSync(process.execPath, ["--check", path.join(root, rel)], { stdio: "pipe" });
  }

  const extSrc = readText(pkg.main);
  assert.ok(
    !extSrc.includes("subscriptions.push(client.start())"),
    "extension.js must not push client.start() Promise directly into subscriptions"
  );

  const registered = new Set();
  for (const m of extSrc.matchAll(/registerCommand\(\s*["']([^"']+)["']/g)) {
    registered.add(m[1]);
  }
  const contributed = new Set((pkg.contributes.commands || []).map((c) => c.command));
  assert.deepEqual(
    [...registered].sort(),
    [...contributed].sort(),
    "package.json contributes.commands must exactly match vscode.commands.registerCommand calls in src/extension.js"
  );
}

function validateREADMEAndPackaging(pkg) {
  const readme = readText("README.md");
  const props = pkg.contributes.configuration.properties;
  for (const [key, schema] of Object.entries(props)) {
    assert.ok(readme.includes(`\`${key}\``), `README.md does not document setting \`${key}\``);
    if (schema.scope) {
      assert.ok(readme.includes(schema.scope), `README.md does not document scope ${schema.scope} for ${key}`);
    }
    if (Array.isArray(schema.enum)) {
      for (const val of schema.enum) {
        assert.ok(readme.includes(`"${val}"`), `README.md does not document enum value "${val}" for ${key}`);
      }
    }
  }
  for (const cmd of pkg.contributes.commands || []) {
    assert.ok(readme.includes(`\`${cmd.command}\``), `README.md does not document command \`${cmd.command}\``);
  }

  const knownOakIds = new Set([
    ...Object.keys(props),
    ...(pkg.contributes.commands || []).map((c) => c.command),
    "oak.proveFile",
    "oak.proveTheorem",
  ]);
  for (const m of readme.matchAll(/`(oak\.[A-Za-z0-9_.-]+)`/g)) {
    const id = m[1];
    if (id === "oak.mod") continue;
    assert.ok(knownOakIds.has(id), `README.md references unknown oak identifier \`${id}\``);
  }

  const ignoreLines = readText(".vscodeignore")
    .split(/\r?\n/)
    .map((line) => line.trim())
    .filter((line) => line.length > 0 && !line.startsWith("#"));
  for (const required of ["test/**", "scripts/**", "**/*.vsix"]) {
    assert.ok(ignoreLines.includes(required), `.vscodeignore must exclude ${required}`);
  }
  assert.ok(
    !ignoreLines.includes("node_modules/**"),
    ".vscodeignore must not exclude node_modules/** while src/extension.js is unbundled"
  );
}

const pkg = validateManifest();
validateLanguageConfigs(pkg);
validateGrammars(pkg);
validateScriptsAndCommands(pkg);
validateREADMEAndPackaging(pkg);
console.log("editors/vscode verification passed");
