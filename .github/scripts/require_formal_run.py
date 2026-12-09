#!/usr/bin/env python3
"""Require a successful Formal Verification run for the release commit.

Gate G4/FE-6 of docs/notes/v1-roadmap-2026-12/release.md: "a release is tied
to a completed formal run on its commit". release.yml calls this before it
builds anything.

The gate asks GitHub for runs of .github/workflows/formal.yml whose head_sha
is exactly the release commit. A run counts only when it is completed with
conclusion success; any one successful run is enough, even if other runs for
the same commit failed. No matching run fails immediately. If a matching run
is still queued or in progress, the gate polls every --poll seconds for at
most --wait seconds (defaults 30 and 1800) and then fails with the runs it
saw. formal.yml does not run on tag pushes, so a tag's commit is covered by
the run from its push to specification (or by a workflow_dispatch run on the
same commit).

Usage:
  require_formal_run.py [--repo OWNER/REPO] [--workflow formal.yml]
                        [--wait SECONDS] [--poll SECONDS]
                        [--runs-json FILE] COMMIT_SHA

--runs-json reads a saved `gh api .../actions/workflows/formal.yml/runs`
response (or a bare list of run objects) instead of calling gh, classifies
once, and exits. It is the dry-run used by test_require_formal_run.py.
"""
import argparse
import json
import os
import subprocess
import sys
import time

DEFAULT_WAIT = 1800.0
DEFAULT_POLL = 30.0


def matching_runs(runs, sha):
    """Return the runs whose head_sha is exactly sha."""
    return [run for run in runs if run.get("head_sha") == sha]


def evaluate(runs, sha):
    """Return (state, matches) for the release commit's formal runs.

    state is one of:
      "success" - at least one run completed with conclusion success;
      "pending" - no success yet, but a run is still queued or in progress;
      "failed"  - every matching run completed without success;
      "missing" - no run of the workflow has this head_sha.
    """
    matches = matching_runs(runs, sha)
    if not matches:
        return "missing", matches
    if any(run.get("status") == "completed" and run.get("conclusion") == "success"
           for run in matches):
        return "success", matches
    if any(run.get("status") != "completed" for run in matches):
        return "pending", matches
    return "failed", matches


def describe(run):
    return (f"run {run.get('id')} event={run.get('event')} "
            f"status={run.get('status')} conclusion={run.get('conclusion')}")


def fetch_runs(repo, workflow, sha):
    """Return the workflow runs GitHub reports for exactly sha."""
    command = [
        "gh", "api", "--method", "GET",
        f"repos/{repo}/actions/workflows/{workflow}/runs",
        "-f", f"head_sha={sha}",
        "-f", "per_page=100",
    ]
    payload = json.loads(subprocess.check_output(command, text=True))
    if isinstance(payload, dict):
        return payload.get("workflow_runs", [])
    return payload


def report(state, matches, sha, workflow):
    """Print the verdict of one classification; return the exit status."""
    if state == "success":
        successful = [run for run in matches
                      if run.get("status") == "completed"
                      and run.get("conclusion") == "success"]
        print(f"formal gate: {workflow} succeeded for {sha} "
              f"({describe(successful[0])})")
        return 0
    if state == "missing":
        print(f"formal gate: no run of {workflow} found for release commit {sha}.",
              file=sys.stderr)
        print("A release requires a completed successful formal run on the exact "
              "commit (G4/FE-6). formal.yml does not run on tag pushes; push the "
              "commit to a branch formal.yml covers or run the Formal Verification "
              "workflow on that commit, then re-run the release.", file=sys.stderr)
        return 1
    if state == "failed":
        print(f"formal gate: {workflow} has no successful run for release commit "
              f"{sha}; {len(matches)} run(s) completed without success:",
              file=sys.stderr)
        for run in matches:
            print(f"  {describe(run)}", file=sys.stderr)
        print("Re-run the Formal Verification workflow on this commit and re-run "
              "the release.", file=sys.stderr)
        return 1
    print(f"formal gate: {workflow} has not completed for release commit {sha}:",
          file=sys.stderr)
    for run in matches:
        print(f"  {describe(run)}", file=sys.stderr)
    return 1


def wait_for_success(repo, workflow, sha, wait, poll):
    deadline = time.monotonic() + wait
    while True:
        state, matches = evaluate(fetch_runs(repo, workflow, sha), sha)
        if state != "pending":
            return report(state, matches, sha, workflow)
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            print(f"formal gate: timed out after {wait:g}s waiting for {workflow} "
                  f"to complete for release commit {sha}.", file=sys.stderr)
            return report(state, matches, sha, workflow)
        delay = min(poll, remaining)
        print(f"formal gate: {workflow} is still running for {sha}; "
              f"waiting {delay:g}s ({remaining:g}s left)")
        time.sleep(delay)


def parse_args(argv):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("sha", help="release commit SHA (40 hex characters)")
    parser.add_argument("--repo", help="OWNER/REPO (default: GH_REPO or GITHUB_REPOSITORY)")
    parser.add_argument("--workflow", default="formal.yml",
                        help="workflow file name (default: formal.yml)")
    parser.add_argument("--wait", type=float, default=DEFAULT_WAIT,
                        help="seconds to wait for an in-progress run (default: 1800)")
    parser.add_argument("--poll", type=float, default=DEFAULT_POLL,
                        help="seconds between polls (default: 30)")
    parser.add_argument("--runs-json",
                        help="classify runs from a saved API response instead of calling gh")
    return parser.parse_args(argv)


def main(argv=None):
    args = parse_args(argv)
    if args.runs_json:
        with open(args.runs_json, encoding="utf-8") as handle:
            payload = json.load(handle)
        runs = payload.get("workflow_runs", []) if isinstance(payload, dict) else payload
        state, matches = evaluate(runs, args.sha)
        return report(state, matches, args.sha, args.workflow)
    repo = (args.repo or os.environ.get("GH_REPO")
            or os.environ.get("GITHUB_REPOSITORY"))
    if not repo:
        print("formal gate: set --repo or GH_REPO/GITHUB_REPOSITORY", file=sys.stderr)
        return 2
    try:
        return wait_for_success(repo, args.workflow, args.sha,
                                max(0.0, args.wait), max(0.1, args.poll))
    except (OSError, subprocess.CalledProcessError, json.JSONDecodeError) as error:
        print(f"formal gate: could not read workflow runs: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())