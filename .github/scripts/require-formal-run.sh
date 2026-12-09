#!/usr/bin/env bash
# Require a successful Formal Verification run for the release commit.
#
# Gate G4/FE-6 of docs/notes/v1-roadmap-2026-12/release.md: a release is tied
# to a completed successful run of formal.yml on its exact commit.
#
# Inputs (environment):
#   GITHUB_REPOSITORY            owner/repo (required)
#   GITHUB_SHA                   release commit SHA (required)
#   FORMAL_WORKFLOW              workflow file name (default: formal.yml)
#   FORMAL_GATE_TIMEOUT_SECONDS  max wait for a run to appear/finish
#                                (default: 5400 = 90 minutes)
#   FORMAL_GATE_POLL_SECONDS     delay between polls (default: 30)
#
# Exit status: 0 when a completed successful run exists; 1 otherwise.
set -euo pipefail

if [ -z "${GITHUB_REPOSITORY:-}" ]; then
  echo "formal gate: GITHUB_REPOSITORY is required" >&2
  exit 2
fi
if [ -z "${GITHUB_SHA:-}" ]; then
  echo "formal gate: GITHUB_SHA is required" >&2
  exit 2
fi

workflow="${FORMAL_WORKFLOW:-formal.yml}"
timeout="${FORMAL_GATE_TIMEOUT_SECONDS:-5400}"
poll="${FORMAL_GATE_POLL_SECONDS:-30}"
deadline=$((SECONDS + timeout))

while true; do
  if ! runs=$(gh run list --repo "$GITHUB_REPOSITORY" --commit "$GITHUB_SHA" \
      --workflow "$workflow" --json status,conclusion,databaseId); then
    echo "formal gate: FAILURE: could not list runs of $workflow for $GITHUB_SHA" >&2
    exit 1
  fi

  # total, active (not completed), and completed/success counts.
  counts=$(printf '%s\n' "$runs" | jq -r '
    [ (length),
      ([.[] | select(.status != "completed")] | length),
      ([.[] | select(.status == "completed" and .conclusion == "success")] | length)
    ] | @tsv')
  IFS=$'\t' read -r total active successful <<< "$counts"

  if [ "$successful" -gt 0 ]; then
    echo "formal gate: SUCCESS: $workflow succeeded for $GITHUB_SHA"
    printf '%s\n' "$runs" | jq -r '.[]
      | select(.status == "completed" and .conclusion == "success")
      | "  run \(.databaseId): status=\(.status) conclusion=\(.conclusion)"'
    exit 0
  fi

  if [ "$total" -gt 0 ] && [ "$active" -eq 0 ]; then
    echo "formal gate: FAILURE: $workflow has no successful run for $GITHUB_SHA; $total run(s) completed without success" >&2
    printf '%s\n' "$runs" | jq -r '.[]
      | "  run \(.databaseId): status=\(.status) conclusion=\(.conclusion // "none")"' >&2
    exit 1
  fi

  if [ "$SECONDS" -ge "$deadline" ]; then
    echo "formal gate: TIMEOUT: no successful run of $workflow for $GITHUB_SHA after ${timeout}s" >&2
    exit 1
  fi

  if [ "$total" -eq 0 ]; then
    echo "formal gate: no run of $workflow found yet for $GITHUB_SHA; waiting ${poll}s"
  else
    echo "formal gate: $workflow still has $active active run(s) for $GITHUB_SHA; waiting ${poll}s"
  fi
  sleep "$poll"
done