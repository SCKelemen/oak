"""Matching, waiting and release-wiring tests for the formal release gate."""
import contextlib
import io
import json
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

import require_formal_run as gate

SHA = "a" * 40
OTHER_SHA = "b" * 40


def make_run(run_id=1, head_sha=SHA, status="completed", conclusion="success",
             event="push"):
    return {
        "id": run_id,
        "head_sha": head_sha,
        "status": status,
        "conclusion": conclusion,
        "event": event,
    }


class MatchingTests(unittest.TestCase):
    def test_only_runs_for_the_exact_commit_match(self):
        runs = [make_run(run_id=1), make_run(run_id=2, head_sha=OTHER_SHA)]
        self.assertEqual([run["id"] for run in gate.matching_runs(runs, SHA)], [1])

    def test_success_on_another_commit_does_not_satisfy_the_gate(self):
        state, matches = gate.evaluate([make_run(head_sha=OTHER_SHA)], SHA)
        self.assertEqual((state, matches), ("missing", []))

    def test_completed_success_on_the_exact_commit_passes(self):
        state, matches = gate.evaluate([make_run()], SHA)
        self.assertEqual(state, "success")
        self.assertEqual(matches, [make_run()])

    def test_any_success_for_the_commit_is_enough(self):
        runs = [
            make_run(run_id=1, conclusion="failure"),
            make_run(run_id=2),
            make_run(run_id=3, status="in_progress", conclusion=None),
        ]
        state, matches = gate.evaluate(runs, SHA)
        self.assertEqual(state, "success")
        self.assertEqual(len(matches), 3)

    def test_queued_or_running_is_pending(self):
        for status in ("queued", "in_progress", "waiting", "requested", "pending"):
            with self.subTest(status=status):
                state, _ = gate.evaluate(
                    [make_run(status=status, conclusion=None)], SHA)
                self.assertEqual(state, "pending")

    def test_completed_without_success_fails(self):
        for conclusion in ("failure", "cancelled", "timed_out", "action_required",
                           "stale", "neutral", "skipped", None):
            with self.subTest(conclusion=conclusion):
                state, _ = gate.evaluate([make_run(conclusion=conclusion)], SHA)
                self.assertEqual(state, "failed")

    def test_a_failure_does_not_hide_a_run_still_in_progress(self):
        runs = [
            make_run(run_id=1, conclusion="failure"),
            make_run(run_id=2, status="in_progress", conclusion=None),
        ]
        self.assertEqual(gate.evaluate(runs, SHA)[0], "pending")

    def test_other_commit_success_does_not_excuse_a_failed_commit(self):
        runs = [
            make_run(run_id=1, head_sha=OTHER_SHA),
            make_run(run_id=2, conclusion="failure"),
        ]
        state, matches = gate.evaluate(runs, SHA)
        self.assertEqual(state, "failed")
        self.assertEqual([run["id"] for run in matches], [2])


class FetchTests(unittest.TestCase):
    def test_query_filters_by_workflow_and_exact_sha(self):
        payload = json.dumps({"workflow_runs": [make_run()]})
        with patch.object(gate.subprocess, "check_output", return_value=payload) as call:
            self.assertEqual(gate.fetch_runs("owner/repo", "formal.yml", SHA), [make_run()])
        command = call.call_args.args[0]
        self.assertEqual(command[:4], ["gh", "api", "--method", "GET"])
        self.assertIn("repos/owner/repo/actions/workflows/formal.yml/runs", command)
        self.assertIn(f"head_sha={SHA}", command)
        self.assertIn("per_page=100", command)


class DryRunTests(unittest.TestCase):
    def classify(self, payload, sha=SHA):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "runs.json"
            path.write_text(json.dumps(payload))
            stdout, stderr = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
                status = gate.main(["--runs-json", str(path), sha])
        return status, stdout.getvalue(), stderr.getvalue()

    def test_success_fixture_exits_zero(self):
        status, stdout, _ = self.classify({"workflow_runs": [make_run()]})
        self.assertEqual(status, 0)
        self.assertIn(SHA, stdout)

    def test_non_matching_sha_fixture_fails_with_clear_message(self):
        status, _, stderr = self.classify({"workflow_runs": [make_run(head_sha=OTHER_SHA)]})
        self.assertEqual(status, 1)
        self.assertIn(f"no run of formal.yml found for release commit {SHA}", stderr)
        self.assertIn("does not run on tag pushes", stderr)

    def test_failed_fixture_lists_the_completed_runs(self):
        status, _, stderr = self.classify(
            {"workflow_runs": [make_run(run_id=7, conclusion="failure")]})
        self.assertEqual(status, 1)
        self.assertIn("run 7", stderr)
        self.assertIn("conclusion=failure", stderr)

    def test_bare_run_list_is_accepted(self):
        status, _, _ = self.classify([make_run()])
        self.assertEqual(status, 0)


class WaitTests(unittest.TestCase):
    def test_pending_run_is_polled_until_success(self):
        pending = [make_run(status="in_progress", conclusion=None)]
        with patch.object(gate, "fetch_runs", side_effect=[pending, [make_run()]]), \
                patch.object(gate.time, "sleep") as sleep, \
                contextlib.redirect_stdout(io.StringIO()):
            status = gate.wait_for_success("owner/repo", "formal.yml", SHA, 100, 10)
        self.assertEqual(status, 0)
        sleep.assert_called_once_with(10)

    def test_pending_run_fails_at_the_bounded_deadline(self):
        pending = [make_run(status="in_progress", conclusion=None)]
        with patch.object(gate, "fetch_runs", return_value=pending), \
                contextlib.redirect_stdout(io.StringIO()), \
                contextlib.redirect_stderr(io.StringIO()) as stderr:
            status = gate.wait_for_success("owner/repo", "formal.yml", SHA, 0, 10)
        self.assertEqual(status, 1)
        self.assertIn("timed out", stderr.getvalue())


class ReleaseWorkflowTests(unittest.TestCase):
    def test_release_gates_the_build_on_the_formal_run(self):
        workflows = Path(__file__).resolve().parents[1] / "workflows"
        release = (workflows / "release.yml").read_text()
        gate_job = re.search(
            r"(?ms)^  formal-gate:\n(.*?)(?=^  [a-z][\w-]*:|\Z)", release)
        self.assertIsNotNone(gate_job, "release.yml has no formal-gate job")
        block = gate_job.group(1)
        self.assertIn("actions: read", block)
        self.assertIn("GITHUB_SHA", block)
        self.assertIn("require_formal_run.py", block)
        qualify = re.search(
            r"(?ms)^  qualify:\n(.*?)(?=^  [a-z][\w-]*:|\Z)", release).group(1)
        self.assertRegex(qualify, r"needs: formal-gate")

    def test_formal_workflow_does_not_run_on_tags(self):
        formal = (Path(__file__).resolve().parents[1] / "workflows" / "formal.yml").read_text()
        triggers = formal.split("permissions:", 1)[0]
        self.assertNotIn("tags:", triggers)


if __name__ == "__main__":
    unittest.main()