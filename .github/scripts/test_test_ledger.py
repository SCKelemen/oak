"""Unit tests for the minimal per-test CI ledger (G1 items 4-5)."""
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import test_ledger as ledger

SHA = "a" * 40
OTHER_SHA = "b" * 40
PACKAGE = "example.com/compiler"


def go_event(action, test=None, package=PACKAGE, elapsed=0.0):
    event = {
        "Time": "2026-12-09T00:00:00Z",
        "Action": action,
        "Package": package,
    }
    if test is not None:
        event["Test"] = test
    if elapsed is not None:
        event["Elapsed"] = elapsed
    return json.dumps(event)


def result(test, status="pass", commit=SHA, lane="lane-a", package=PACKAGE,
           elapsed=1.0):
    return json.dumps({
        "commit": commit,
        "lane": lane,
        "package": package,
        "test": test,
        "status": status,
        "elapsed_seconds": elapsed,
    })


def run_cli(argv, stdin=""):
    stdout, stderr = io.StringIO(), io.StringIO()
    with patch.object(sys, "stdin", io.StringIO(stdin)), \
            contextlib.redirect_stdout(stdout), \
            contextlib.redirect_stderr(stderr):
        status = ledger.main(argv)
    return status, stdout.getvalue(), stderr.getvalue()


class ReduceTests(unittest.TestCase):
    def test_pass_fail_skip_top_level_final_results(self):
        stdin = "\n".join([
            go_event("start", "TestPass"),
            go_event("output", "TestPass"),
            go_event("pass", "TestPass", elapsed=1.25),
            go_event("fail", "TestFail", elapsed=2.5),
            go_event("skip", "TestSkip", elapsed=0),
        ]) + "\n"
        status, stdout, stderr = run_cli(
            ["reduce", "--commit", SHA, "--lane", "ci-test"], stdin)
        self.assertEqual(status, 0, stderr)
        records = [json.loads(line) for line in stdout.splitlines()]
        self.assertEqual(records, [
            {"commit": SHA, "lane": "ci-test", "package": PACKAGE,
             "test": "TestPass", "status": "pass", "elapsed_seconds": 1.25},
            {"commit": SHA, "lane": "ci-test", "package": PACKAGE,
             "test": "TestFail", "status": "fail", "elapsed_seconds": 2.5},
            {"commit": SHA, "lane": "ci-test", "package": PACKAGE,
             "test": "TestSkip", "status": "skip", "elapsed_seconds": 0},
        ])

    def test_subtests_are_ignored(self):
        stdin = "\n".join([
            go_event("pass", "TestParent/child", elapsed=0.1),
            go_event("skip", "TestParent/other", elapsed=0.1),
            go_event("pass", "TestParent", elapsed=0.2),
        ]) + "\n"
        status, stdout, stderr = run_cli(
            ["reduce", "--commit", SHA, "--lane", "ci-test"], stdin)
        self.assertEqual(status, 0, stderr)
        records = [json.loads(line) for line in stdout.splitlines()]
        self.assertEqual([record["test"] for record in records], ["TestParent"])

    def test_non_test_events_are_ignored(self):
        stdin = "\n".join([
            go_event("start", package=PACKAGE),
            go_event("output", package=PACKAGE),
            go_event("pass", package=PACKAGE, elapsed=3.0),
            go_event("bench", "BenchmarkThing", elapsed=1.0),
        ]) + "\n"
        status, stdout, stderr = run_cli(
            ["reduce", "--commit", SHA, "--lane", "ci-test"], stdin)
        self.assertEqual(status, 0, stderr)
        self.assertEqual(stdout, "")

    def test_malformed_json_line_fails(self):
        stdin = go_event("pass", "TestPass") + "\n{not json\n"
        status, stdout, stderr = run_cli(
            ["reduce", "--commit", SHA, "--lane", "ci-test"], stdin)
        self.assertEqual(status, 1)
        self.assertEqual(stdout, "")
        self.assertIn("line 2: malformed JSON", stderr)

    def test_input_file_is_reduced(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "events.jsonl"
            path.write_text(go_event("pass", "TestFromInput", elapsed=0.5) + "\n")
            status, stdout, stderr = run_cli(
                ["reduce", "--input", str(path),
                 "--commit", SHA, "--lane", "ci-test"])
        self.assertEqual(status, 0, stderr)
        record = json.loads(stdout)
        self.assertEqual((record["test"], record["status"]), ("TestFromInput", "pass"))


class MergeTests(unittest.TestCase):
    def run_merge(self, expected_text, result_texts, exceptions_text=None,
                  commit=SHA, lane="lane-b"):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            expected = root / "expected.tsv"
            expected.write_text(expected_text)
            argv = ["merge", "--expected", str(expected),
                    "--commit", commit, "--lane", lane]
            for index, text in enumerate(result_texts):
                path = root / f"results-{index}.jsonl"
                path.write_text(text)
                argv += ["--results", str(path)]
            if exceptions_text is not None:
                exceptions = root / "exceptions.json"
                exceptions.write_text(exceptions_text)
                argv += ["--exceptions", str(exceptions)]
            return run_cli(argv)

    def test_pass_on_second_lane_satisfies_the_inventory(self):
        expected = json.dumps([{"package": PACKAGE, "test": "TestAlpha"}])
        first = result("TestAlpha", status="fail", lane="lane-a") + "\n"
        second = result("TestAlpha", status="pass", lane="lane-b") + "\n"
        status, stdout, stderr = self.run_merge(expected, [first, second])
        self.assertEqual(status, 0, stderr)
        self.assertIn("1 passed, 0 excepted, 0 missing", stdout)

    def test_missing_test_is_listed_and_fails(self):
        expected = f"{PACKAGE}\tTestAlpha\n{PACKAGE}\tTestBeta\n"
        results = result("TestAlpha", status="pass") + "\n"
        status, stdout, stderr = self.run_merge(expected, [results])
        self.assertEqual(status, 1)
        self.assertIn(f"missing {PACKAGE}\tTestBeta", stdout)
        self.assertNotIn(f"missing {PACKAGE}\tTestAlpha", stdout)

    def test_skip_only_test_fails(self):
        expected = f"{PACKAGE}\tTestAlpha\n"
        results = result("TestAlpha", status="skip") + "\n"
        status, stdout, stderr = self.run_merge(expected, [results])
        self.assertEqual(status, 1)
        self.assertIn(f"missing {PACKAGE}\tTestAlpha (statuses: skip)", stdout)

    def test_exception_with_reason_excuses_a_missing_pass(self):
        expected = f"{PACKAGE}\tTestAlpha\n"
        results = result("TestAlpha", status="skip") + "\n"
        exceptions = json.dumps([{
            "package": PACKAGE,
            "test": "TestAlpha",
            "reason": "host-gated: runs only on darwin/arm64",
        }])
        status, stdout, stderr = self.run_merge(
            expected, [results], exceptions_text=exceptions)
        self.assertEqual(status, 0, stderr)
        self.assertIn("1 excepted", stdout)
        self.assertIn("host-gated", stdout)

    def test_exception_without_reason_fails(self):
        expected = f"{PACKAGE}\tTestAlpha\n"
        for exception in (
            {"package": PACKAGE, "test": "TestAlpha"},
            {"package": PACKAGE, "test": "TestAlpha", "reason": "   "},
        ):
            with self.subTest(exception=exception):
                status, _, stderr = self.run_merge(
                    expected, [""], exceptions_text=json.dumps([exception]))
                self.assertEqual(status, 1)
                self.assertIn("non-empty reason", stderr)

    def test_pass_for_another_commit_does_not_satisfy_the_inventory(self):
        expected = f"{PACKAGE}\tTestAlpha\n"
        results = result("TestAlpha", status="pass", commit=OTHER_SHA) + "\n"
        status, stdout, stderr = self.run_merge(expected, [results])
        self.assertEqual(status, 1)
        self.assertIn(f"missing {PACKAGE}\tTestAlpha (no result for this commit)",
                      stdout)

    def test_malformed_result_fails_closed(self):
        expected = f"{PACKAGE}\tTestAlpha\n"
        status, _, stderr = self.run_merge(expected, ["not json\n"])
        self.assertEqual(status, 1)
        self.assertIn("malformed JSON result", stderr)

        bad_status = json.loads(result("TestAlpha"))
        bad_status["status"] = "error"
        status, _, stderr = self.run_merge(
            expected, [json.dumps(bad_status) + "\n"])
        self.assertEqual(status, 1)
        self.assertIn("status must be one of pass, fail, skip", stderr)


if __name__ == "__main__":
    unittest.main()