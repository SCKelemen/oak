#!/usr/bin/env python3
"""Require nonempty checked-in release notes for a tagged release.

R4-x1 of docs/notes/v1-roadmap-2026-12/release.md: the draft release for a tag
uses a checked-in notes file, not generated notes. release.yml calls this
before it builds anything; a missing or empty docs/releases/<tag>.md fails
the run. Empty-tag rehearsals do not call this check.

Usage:
  require_release_notes.py [--root DIRECTORY] --tag TAG
"""
import argparse
from pathlib import Path
import sys


def notes_path(tag, root="."):
    return Path(root) / "docs" / "releases" / f"{tag}.md"


def check_notes(tag, root="."):
    """Return (state, path), where state is missing, empty, or present."""
    path = notes_path(tag, root)
    if not path.is_file():
        return "missing", path
    if not path.read_text(encoding="utf-8").strip():
        return "empty", path
    return "present", path


def parse_args(argv):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--tag", required=True, help="release tag")
    parser.add_argument("--root", default=".",
                        help="repository root (default: current directory)")
    return parser.parse_args(argv)


def main(argv=None):
    args = parse_args(argv)
    try:
        state, path = check_notes(args.tag, args.root)
    except (OSError, UnicodeError) as error:
        print(f"release notes: could not read {notes_path(args.tag, args.root)}: "
              f"{error}", file=sys.stderr)
        return 2
    if state == "present":
        print(f"release notes: {path} is present and nonempty")
        return 0
    print(f"release notes: {path} is {state}.", file=sys.stderr)
    print(f"Commit nonempty release notes at docs/releases/{args.tag}.md before "
          f"tagging. The file is the draft release's notes; --generate-notes is "
          f"not used (R4-x1).", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())