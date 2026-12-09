#!/usr/bin/env python3
"""Reduce `go test -json` streams to a per-test ledger and merge lane ledgers.

This is the minimal per-test CI result ledger of roadmap G1 items 4-5
(docs/notes/v1-roadmap-2026-12/release.md section 2.3): a reduced result names
one top-level test's final status for one commit and lane, and merge fails when
an expected test has no PASS on any lane unless an exception names it with a
non-empty reason.

Usage:
  test_ledger.py reduce [--input FILE] --commit SHA --lane LANE
  test_ledger.py merge --expected FILE --results FILE [FILE ...]
                       [--exceptions FILE] --commit SHA --lane LANE

reduce reads a `go test -json` stream on stdin (or --input) and writes JSONL
records with fields {commit, lane, package, test, status, elapsed_seconds}.
Only top-level test final events are kept; subtests and non-test events are
ignored. A malformed JSON line exits nonzero.

merge reads an expected inventory (package<TAB>test per line, or a JSON list of
{package, test} objects) and one or more reduced JSONL files. It succeeds only
when every expected (package, test) has at least one pass for --commit on any
lane. Missing tests, malformed inputs, and exceptions without a reason fail
closed.
"""
import argparse
import json
import sys

STATUSES = ("pass", "fail", "skip")
REQUIRED_RESULT_FIELDS = ("commit", "lane", "package", "test")


def _require_text(value, description):
    if not isinstance(value, str) or not value:
        raise ValueError(f"{description} must be a non-empty string")
    return value


def reduce_lines(lines, commit, lane):
    """Return the top-level test final records in a `go test -json` stream."""
    records = []
    for lineno, line in enumerate(lines, 1):
        if not line.strip():
            continue
        try:
            event = json.loads(line)
        except json.JSONDecodeError as error:
            raise ValueError(f"line {lineno}: malformed JSON: {error}") from error
        if not isinstance(event, dict):
            raise ValueError(f"line {lineno}: expected a JSON object")
        action = event.get("Action")
        if action not in STATUSES:
            continue
        test = event.get("Test")
        if test is None:
            # Package-level final event, not a test result.
            continue
        _require_text(test, f"line {lineno}: Test")
        if "/" in test:
            # Subtests are deliberately out of this minimal ledger's scope.
            continue
        package = _require_text(event.get("Package"), f"line {lineno}: Package")
        elapsed = event.get("Elapsed", 0.0)
        if isinstance(elapsed, bool) or not isinstance(elapsed, (int, float)):
            raise ValueError(f"line {lineno}: Elapsed must be a number")
        records.append({
            "commit": commit,
            "lane": lane,
            "package": package,
            "test": test,
            "status": action,
            "elapsed_seconds": elapsed,
        })
    return records


def parse_expected(text, source):
    """Return the set of (package, test) pairs in an expected inventory."""
    expected = set()
    if text.lstrip().startswith("["):
        try:
            entries = json.loads(text)
        except json.JSONDecodeError as error:
            raise ValueError(f"{source}: malformed JSON: {error}") from error
        if not isinstance(entries, list):
            raise ValueError(f"{source}: expected a JSON list of {{package, test}}")
        for index, entry in enumerate(entries):
            if not isinstance(entry, dict):
                raise ValueError(f"{source}: entry {index} is not an object")
            package = _require_text(entry.get("package"),
                                    f"{source}: entry {index} package")
            test = _require_text(entry.get("test"),
                                 f"{source}: entry {index} test")
            expected.add((package, test))
    else:
        for lineno, line in enumerate(text.splitlines(), 1):
            if not line.strip():
                continue
            fields = line.split("\t")
            if len(fields) != 2 or not fields[0] or not fields[1]:
                raise ValueError(
                    f"{source}:{lineno}: expected package<TAB>test")
            expected.add((fields[0], fields[1]))
    if not expected:
        raise ValueError(f"{source}: expected inventory is empty")
    return expected


def parse_exceptions(text, source):
    """Return {(package, test): reason} for a JSON exception list."""
    try:
        entries = json.loads(text)
    except json.JSONDecodeError as error:
        raise ValueError(f"{source}: malformed JSON: {error}") from error
    if not isinstance(entries, list):
        raise ValueError(f"{source}: expected a JSON list of exceptions")
    exceptions = {}
    for index, entry in enumerate(entries):
        if not isinstance(entry, dict):
            raise ValueError(f"{source}: exception {index} is not an object")
        package = _require_text(entry.get("package"),
                                f"{source}: exception {index} package")
        test = _require_text(entry.get("test"),
                             f"{source}: exception {index} test")
        reason = entry.get("reason")
        if not isinstance(reason, str) or not reason.strip():
            raise ValueError(
                f"{source}: exception {package} {test} requires a non-empty reason")
        exceptions[(package, test)] = reason
    return exceptions


def parse_results(text, source):
    """Return validated result records from one reduced JSONL file."""
    records = []
    for lineno, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        try:
            record = json.loads(line)
        except json.JSONDecodeError as error:
            raise ValueError(
                f"{source}:{lineno}: malformed JSON result: {error}") from error
        if not isinstance(record, dict):
            raise ValueError(f"{source}:{lineno}: result is not a JSON object")
        for field in REQUIRED_RESULT_FIELDS:
            _require_text(record.get(field), f"{source}:{lineno}: {field}")
        if record.get("status") not in STATUSES:
            raise ValueError(
                f"{source}:{lineno}: status must be one of {', '.join(STATUSES)}")
        elapsed = record.get("elapsed_seconds")
        if isinstance(elapsed, bool) or not isinstance(elapsed, (int, float)):
            raise ValueError(
                f"{source}:{lineno}: elapsed_seconds must be a number")
        records.append(record)
    return records


def merge_results(expected, exceptions, records, commit):
    """Return (passed, statuses, excused, missing) for one commit.

    passed is the set of expected tests with a pass on any lane. statuses maps
    every expected test seen for the commit to its set of statuses. excused and
    missing partition the expected tests that have no pass.
    """
    statuses = {}
    passed = set()
    for record in records:
        if record["commit"] != commit:
            continue
        key = (record["package"], record["test"])
        if key not in expected:
            # A lane ledger may cover more than this shard's inventory.
            continue
        statuses.setdefault(key, set()).add(record["status"])
        if record["status"] == "pass":
            passed.add(key)
    excused = set()
    missing = set()
    for key in expected - passed:
        if key in exceptions:
            excused.add(key)
        else:
            missing.add(key)
    return passed, statuses, excused, missing


def command_reduce(args):
    try:
        if args.input == "-":
            records = reduce_lines(sys.stdin, args.commit, args.lane)
        else:
            with open(args.input, encoding="utf-8") as stream:
                records = reduce_lines(stream, args.commit, args.lane)
    except (OSError, UnicodeError, ValueError) as error:
        print(f"reduce: {error}", file=sys.stderr)
        return 1
    for record in records:
        print(json.dumps(record, sort_keys=True, separators=(",", ":")))
    return 0


def command_merge(args):
    try:
        with open(args.expected, encoding="utf-8") as stream:
            expected = parse_expected(stream.read(), args.expected)
        exceptions = {}
        if args.exceptions:
            with open(args.exceptions, encoding="utf-8") as stream:
                exceptions = parse_exceptions(stream.read(), args.exceptions)
        records = []
        for group in args.results:
            for path in group:
                with open(path, encoding="utf-8") as stream:
                    records.extend(parse_results(stream.read(), path))
    except (OSError, UnicodeError, ValueError) as error:
        print(f"merge: {error}", file=sys.stderr)
        return 1

    passed, statuses, excused, missing = merge_results(
        expected, exceptions, records, args.commit)
    print(f"ledger merge: commit {args.commit} lane {args.lane}")
    print(f"expected {len(expected)} top-level test(s): "
          f"{len(passed)} passed, {len(excused)} excepted, {len(missing)} missing")
    for package, test in sorted(excused):
        print(f"  excepted {package}\t{test}: {exceptions[(package, test)]}")
    for package, test in sorted(missing):
        seen = statuses.get((package, test))
        detail = "no result for this commit" if not seen else (
            "statuses: " + ", ".join(sorted(seen)))
        print(f"  missing {package}\t{test} ({detail})")
    if missing:
        return 1
    return 0


def build_parser():
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter)
    subparsers = parser.add_subparsers(dest="command", required=True)

    reduce_parser = subparsers.add_parser(
        "reduce",
        help="reduce a `go test -json` stream to top-level JSONL results",
        description="Read a `go test -json` stream and emit JSONL top-level "
                    "test final results. Subtests and non-test events are ignored.")
    reduce_parser.add_argument(
        "--input", default="-",
        help="`go test -json` file to read (default: stdin)")
    reduce_parser.add_argument(
        "--commit", required=True,
        help="commit SHA to stamp on every emitted record")
    reduce_parser.add_argument(
        "--lane", required=True,
        help="lane name to stamp on every emitted record")
    reduce_parser.set_defaults(func=command_reduce)

    merge_parser = subparsers.add_parser(
        "merge",
        help="fail when an expected test has no pass for the commit",
        description="Merge reduced JSONL lane results. Every expected "
                    "(package, test) needs at least one pass for --commit on "
                    "any lane, unless an exception carries a non-empty reason.")
    merge_parser.add_argument(
        "--expected", required=True,
        help="expected inventory: package<TAB>test per line, or a JSON list "
             "of {package, test}")
    merge_parser.add_argument(
        "--results", required=True, action="append", nargs="+",
        help="reduced JSONL result file(s); may be repeated")
    merge_parser.add_argument(
        "--exceptions",
        help="JSON list of {package, test, reason} exceptions")
    merge_parser.add_argument(
        "--commit", required=True,
        help="commit SHA whose results must satisfy the inventory")
    merge_parser.add_argument(
        "--lane", required=True,
        help="lane being merged (reported in the summary)")
    merge_parser.set_defaults(func=command_merge)
    return parser


def main(argv=None):
    args = build_parser().parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())