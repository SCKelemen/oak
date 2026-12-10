#!/usr/bin/env python3
"""Require a successful same-commit release rehearsal for a tagged release.

R4/CIR-08 of docs/notes/v1-roadmap-2026-12/release.md: a commit is qualified
before it is tagged. For every release.yml run with a nonempty release tag,
this gate requires a completed successful release.yml workflow_dispatch run
whose head_sha is exactly the tag's commit and whose display title is
"Release rehearsal <full-sha>". The title is the run-name release.yml gives
only to dispatches with an empty tag input. Tag-input dispatches, tag pushes,
failed runs, and runs for another commit never satisfy the gate.

Usage:
  require_release_rehearsal.py [--repo OWNER/REPO] [--workflow release.yml]
                               [--runs-json FILE] COMMIT_SHA

--runs-json reads a saved `gh api .../actions/workflows/release.yml/runs`
response (or a bare list of run objects) instead of calling gh, classifies it
once, and exits. It is the dry-run used by test_require_release_rehearsal.py.
"""
import argparse
import json
import os
import re
import subprocess
import sys


def rehearsal_title(sha):
    return f"Release rehearsal {sha}"


def matching_runs(runs, sha):
    """Return empty-tag rehearsals of release.yml at exactly sha."""
    title = rehearsal_title(sha)
    return [
        run for run in runs
        if run.get("head_sha") == sha
        and run.get("event") == "workflow_dispatch"
        and run.get("display_title") == title
    ]


def evaluate(runs, sha):
    """Return (state, matches) for the tag commit's rehearsal runs.

    state is one of:
      "success" - at least one rehearsal completed with conclusion success;
      "pending" - no success, but a rehearsal is still queued or in progress;
      "failed"  - every rehearsal completed without success;
      "missing" - no empty-tag rehearsal run exists at this exact commit.
    """
    matches = matching_runs(runs, sha)
    if not matches:
        return "missing", matches
    if any(run.get("status") == "completed"
           and run.get("conclusion") == "success" for run in matches):
        return "success", matches
    if any(run.get("status") != "completed" for run in matches):
        return "pending", matches
    return "failed", matches


def describe(run):
    return (f"run {run.get('id')} event={run.get('event')} "
            f"status={run.get('status')} conclusion={run.get('conclusion')} "
            f"title={run.get('display_title')!r}")


def runs_from_payload(payload):
    runs = payload.get("workflow_runs") if isinstance(payload, dict) else payload
    if not isinstance(runs, list):
        raise ValueError("workflow run response has no workflow_runs list")
    return runs


def fetch_runs(repo, workflow, sha):
    """Return workflow_dispatch runs GitHub reports for exactly sha."""
    command = [
        "gh", "api", "--method", "GET",
        f"repos/{repo}/actions/workflows/{workflow}/runs",
        "-f", f"head_sha={sha}",
        "-f", "event=workflow_dispatch",
        "-f", "per_page=100",
    ]
    payload = json.loads(subprocess.check_output(command, text=True))
    return runs_from_payload(payload)


def report(state, matches, sha, workflow):
    """Print the verdict of one classification; return the exit status."""
    if state == "success":
        successful = [run for run in matches
                      if run.get("status") == "completed"
                      and run.get("conclusion") == "success"]
        print(f"release gate: {workflow} rehearsal succeeded for {sha} "
              f"({describe(successful[0])})")
        return 0
    if state == "missing":
        print(f"release gate: no empty-tag rehearsal of {workflow} found for "
              f"release commit {sha}.", file=sys.stderr)
        print(f"A tagged release requires a completed successful "
              f"workflow_dispatch run titled {rehearsal_title(sha)!r} at the "
              f"exact tag commit (R4/CIR-08). Tag pushes and dispatches with a "
              f"tag input do not qualify. Rehearse the same commit with an "
              f"empty tag input, then re-run the release.", file=sys.stderr)
        return 1
    if state == "pending":
        print(f"release gate: {workflow} rehearsal has not completed for "
              f"release commit {sha}:", file=sys.stderr)
        for run in matches:
            print(f"  {describe(run)}", file=sys.stderr)
        print("Wait for the rehearsal to complete successfully, then re-run "
              "the release.", file=sys.stderr)
        return 1
    print(f"release gate: {workflow} has no successful empty-tag rehearsal for "
          f"release commit {sha}; {len(matches)} rehearsal run(s) completed "
          f"without success:", file=sys.stderr)
    for run in matches:
        print(f"  {describe(run)}", file=sys.stderr)
    print("Re-run the Release workflow with an empty tag input on this exact "
          "commit, then re-run the release.", file=sys.stderr)
    return 1


def parse_args(argv):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("sha", help="release commit SHA (40 hex characters)")
    parser.add_argument("--repo",
                        help="OWNER/REPO (default: GH_REPO or GITHUB_REPOSITORY)")
    parser.add_argument("--workflow", default="release.yml",
                        help="workflow file name (default: release.yml)")
    parser.add_argument("--runs-json",
                        help="classify runs from a saved API response instead of calling gh")
    return parser.parse_args(argv)


def main(argv=None):
    args = parse_args(argv)
    if not re.fullmatch(r"[0-9a-fA-F]{40}", args.sha):
        print("release gate: COMMIT_SHA must be a full 40-character SHA",
              file=sys.stderr)
        return 2
    if args.runs_json:
        try:
            with open(args.runs_json, encoding="utf-8") as handle:
                runs = runs_from_payload(json.load(handle))
        except (OSError, ValueError, json.JSONDecodeError) as error:
            print(f"release gate: could not read rehearsal fixture: {error}",
                  file=sys.stderr)
            return 2
        state, matches = evaluate(runs, args.sha)
        return report(state, matches, args.sha, args.workflow)
    repo = (args.repo or os.environ.get("GH_REPO")
            or os.environ.get("GITHUB_REPOSITORY"))
    if not repo:
        print("release gate: set --repo or GH_REPO/GITHUB_REPOSITORY",
              file=sys.stderr)
        return 2
    try:
        state, matches = evaluate(fetch_runs(repo, args.workflow, args.sha),
                                  args.sha)
        return report(state, matches, args.sha, args.workflow)
    except (OSError, subprocess.CalledProcessError, ValueError,
            json.JSONDecodeError) as error:
        print(f"release gate: could not read release workflow runs: {error}",
              file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())