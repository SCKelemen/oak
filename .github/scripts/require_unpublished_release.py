#!/usr/bin/env python3
"""Fail before a build when a tag already names a published GitHub release.

Published releases and their assets are immutable. release.yml calls this
before it builds anything for a nonempty tag. An existing draft may be
rebuilt, and a tag with no release may proceed to draft creation. The
publish job keeps its isDraft check as defense in depth.

The GitHub API's "get a release by tag" endpoint returns 404 when the tag has
no release. Any other API failure fails closed: a release run must never
build on top of an uncertain published state.

Usage:
  require_unpublished_release.py [--repo OWNER/REPO] --tag TAG
"""
import argparse
import json
import os
import re
import subprocess
import sys

HTTP_STATUS = re.compile(r"^HTTP/\d+(?:\.\d+)?\s+(\d{3})(?:\s|$)", re.MULTILINE)


class ReleaseLookupError(RuntimeError):
    pass


def response_status(output):
    match = HTTP_STATUS.search(output)
    return int(match.group(1)) if match else None


def response_json(output):
    parts = re.split(r"\r?\n\r?\n", output, maxsplit=1)
    if len(parts) != 2:
        raise ReleaseLookupError("GitHub API response had no body")
    try:
        return json.loads(parts[1])
    except json.JSONDecodeError as error:
        raise ReleaseLookupError(f"GitHub API response was not JSON: {error}") from error


def release_state(result):
    """Classify a gh api --include result as missing, draft, or published."""
    status = response_status(result.stdout)
    if status == 404:
        return "missing"
    if result.returncode != 0:
        detail = result.stderr.strip() or result.stdout.strip()
        raise ReleaseLookupError(
            f"gh api exited {result.returncode} (HTTP {status or 'unknown'}): "
            f"{detail}")
    if status is None or not 200 <= status < 300:
        raise ReleaseLookupError(f"unexpected GitHub API response status: {status}")
    payload = response_json(result.stdout)
    if not isinstance(payload, dict) or not isinstance(payload.get("draft"), bool):
        raise ReleaseLookupError("GitHub release response had no boolean draft field")
    return "draft" if payload["draft"] else "published"


def fetch_release(repo, tag):
    return subprocess.run(
        [
            "gh", "api", "--method", "GET", "--include",
            f"repos/{repo}/releases/tags/{tag}",
        ],
        text=True,
        capture_output=True,
        check=False,
    )


def parse_args(argv):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--tag", required=True, help="release tag")
    parser.add_argument("--repo",
                        help="OWNER/REPO (default: GH_REPO or GITHUB_REPOSITORY)")
    return parser.parse_args(argv)


def main(argv=None):
    args = parse_args(argv)
    repo = (args.repo or os.environ.get("GH_REPO")
            or os.environ.get("GITHUB_REPOSITORY"))
    if not repo:
        print("release immutability: set --repo or GH_REPO/GITHUB_REPOSITORY",
              file=sys.stderr)
        return 2
    try:
        state = release_state(fetch_release(repo, args.tag))
    except (OSError, ReleaseLookupError) as error:
        print(f"release immutability: could not determine whether {args.tag} "
              f"is published: {error}", file=sys.stderr)
        return 2
    if state == "published":
        print(f"release immutability: {args.tag} already names a published "
              f"GitHub release. Published releases, their assets, and their "
              f"tags are immutable; cut a new version instead.", file=sys.stderr)
        return 1
    if state == "draft":
        print(f"release immutability: {args.tag} is an existing draft; its "
              f"notes and assets may be rebuilt")
    else:
        print(f"release immutability: {args.tag} has no GitHub release; a "
              f"draft may be created")
    return 0


if __name__ == "__main__":
    sys.exit(main())