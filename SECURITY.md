# Security Policy

## Reporting a Vulnerability

Please report security vulnerabilities responsibly rather than opening a public
issue for an unpatched exploit.

- **GitHub Security Advisories (preferred):** use the repository's
  [Security Advisories](https://github.com/SCKelemen/oak/security/advisories/new)
  form to share a private report and reproduction.
- **Email:** contact the maintainer directly (see commit author metadata in
  `git log`) with `[SECURITY]` in the subject line.

Include:
- the commit hash or release tag (`oak version`),
- the target platform (`oak env OAKOS OAKARCH`),
- a minimal `.oak` program, `oak.mod`, or CLI invocation that reproduces the
  issue, and
- what security or soundness invariant was violated.

## Scope & Security Boundaries

Oak treats the following classes of defects as security-critical:

1. **Memory safety & undefined behavior in the safe subset:** out-of-bounds
   reads/writes, dangling views/spans, use-after-move, or refinement bypasses in
   code without `unsafe` or `c.extern`.
2. **Prover & `--verified` soundness:** a false or trapping theorem reported as
   `decided` or `proved`, or an unproven body admitted by `oak build --verified`.
3. **Cache & supply-chain integrity:**
   - Tampering with cached dependencies under `$OAKMODCACHE` (pinned entries
     are verified against `$OAKMODCACHE/.archives/<sha256>.tar.gz` and the
     manifest's `sha256:` pin, not co-located `.oakdigest` metadata alone).
   - Tampering with user-private build/proof caches (`$OAKCACHE`,
     `$OAKPROOFCACHE`; `--verified` always verifies bodies fresh).
   - Arbitrary command execution or file writes outside explicitly named output
     paths, caches, and private scratch directories.
4. **LSP & editor trust boundaries:** untrusted workspace command execution,
   FIFO/device hangs, or unbounded memory consumption on hostile inputs.

For the complete Trusted Computing Base (TCB) boundary — including what is
verified vs. assumed (Go bootstrap frontend, host C compiler on the C lane, OS
loader, hardware) — see
[`docs/proving/05-verified-builds-and-tcb.md`](docs/proving/05-verified-builds-and-tcb.md)
and [`docs/spec/126-verification-chain.md`](docs/spec/126-verification-chain.md).

## Release Verification

Every published release archive ships with `SHA256SUMS` and
`THIRD-PARTY-NOTICES.txt`. Always verify the archive digest before extracting;
see [`docs/install.md`](docs/install.md) and
[`docs/RELEASING.md`](docs/RELEASING.md).
