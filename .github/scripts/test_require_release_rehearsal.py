"""Matching, dry-run and release-wiring tests for the rehearsal gate."""
import contextlib
import io
import json
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

import require_release_rehearsal as gate

SHA = "a" * 40
OTHER_SHA = "b" * 40


def make_run(run_id=1, head_sha=SHA, status="completed", conclusion="success",
             event="workflow_dispatch", display_title=None):
    if display_title is None:
        display_title = gate.rehearsal_title(head_sha)
    return {
        "id": run_id,
        "head_sha": head_sha,
        "status": status,
        "conclusion": conclusion,
        "event": event,
        "display_title": display_title,
    }


class MatchingTests(unittest.TestCase):
    def test_empty_tag_rehearsal_on_the_exact_commit_matches(self):
        self.assertEqual(gate.matching_runs([make_run()], SHA), [make_run()])

    def test_rehearsal_on_another_commit_does_not_match(self):
        state, matches = gate.evaluate([make_run(head_sha=OTHER_SHA)], SHA)
        self.assertEqual((state, matches), ("missing", []))

    def test_tag_input_run_does_not_match(self):
        run = make_run(display_title=f"Release tag v0.1.0 ({SHA})")
        state, matches = gate.evaluate([run], SHA)
        self.assertEqual((state, matches), ("missing", []))

    def test_tag_push_run_does_not_match(self):
        run = make_run(event="push")
        state, matches = gate.evaluate([run], SHA)
        self.assertEqual((state, matches), ("missing", []))

    def test_completed_success_on_the_exact_commit_passes(self):
        state, matches = gate.evaluate([make_run()], SHA)
        self.assertEqual(state, "success")
        self.assertEqual(matches, [make_run()])

    def test_any_successful_rehearsal_for_the_commit_is_enough(self):
        runs = [
            make_run(run_id=1, conclusion="failure"),
            make_run(run_id=2),
            make_run(run_id=3, status="in_progress", conclusion=None),
        ]
        state, matches = gate.evaluate(runs, SHA)
        self.assertEqual(state, "success")
        self.assertEqual(len(matches), 3)

    def test_queued_or_running_rehearsal_fails_closed(self):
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

    def test_tag_input_success_does_not_excuse_a_failed_rehearsal(self):
        runs = [
            make_run(run_id=1, display_title=f"Release tag v0.1.0 ({SHA})"),
            make_run(run_id=2, conclusion="failure"),
        ]
        state, matches = gate.evaluate(runs, SHA)
        self.assertEqual(state, "failed")
        self.assertEqual([run["id"] for run in matches], [2])


class FetchTests(unittest.TestCase):
    def test_query_filters_by_workflow_sha_and_dispatch_event(self):
        payload = json.dumps({"workflow_runs": [make_run()]})
        with patch.object(gate.subprocess, "check_output", return_value=payload) as call:
            self.assertEqual(
                gate.fetch_runs("owner/repo", "release.yml", SHA), [make_run()])
        command = call.call_args.args[0]
        self.assertEqual(command[:4], ["gh", "api", "--method", "GET"])
        self.assertIn("repos/owner/repo/actions/workflows/release.yml/runs", command)
        self.assertIn(f"head_sha={SHA}", command)
        self.assertIn("event=workflow_dispatch", command)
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

    def test_different_commit_fixture_fails(self):
        status, _, stderr = self.classify(
            {"workflow_runs": [make_run(head_sha=OTHER_SHA)]})
        self.assertEqual(status, 1)
        self.assertIn(f"no empty-tag rehearsal of release.yml found for release "
                      f"commit {SHA}", stderr)

    def test_tag_input_fixture_fails_and_is_not_a_rehearsal(self):
        status, _, stderr = self.classify({"workflow_runs": [
            make_run(display_title=f"Release tag v0.1.0 ({SHA})")]})
        self.assertEqual(status, 1)
        self.assertIn("dispatches with a tag input do not qualify", stderr)

    def test_failed_fixture_lists_the_completed_runs(self):
        status, _, stderr = self.classify(
            {"workflow_runs": [make_run(run_id=7, conclusion="failure")]})
        self.assertEqual(status, 1)
        self.assertIn("run 7", stderr)
        self.assertIn("conclusion=failure", stderr)

    def test_in_progress_fixture_fails_without_waiting(self):
        status, _, stderr = self.classify({"workflow_runs": [
            make_run(run_id=8, status="in_progress", conclusion=None)]})
        self.assertEqual(status, 1)
        self.assertIn("has not completed", stderr)

    def test_bare_run_list_is_accepted(self):
        status, _, _ = self.classify([make_run()])
        self.assertEqual(status, 0)

    def test_malformed_fixture_fails_closed(self):
        status, _, stderr = self.classify({"workflow_runs": {}})
        self.assertEqual(status, 2)
        self.assertIn("could not read rehearsal fixture", stderr)


class ReleaseWorkflowTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        workflows = Path(__file__).resolve().parents[1] / "workflows"
        cls.release = (workflows / "release.yml").read_text()

    def job(self, name):
        match = re.search(
            rf"(?ms)^  {re.escape(name)}:\n(.*?)(?=^  [a-z][\w-]*:|\Z)",
            self.release)
        self.assertIsNotNone(match, f"release.yml has no {name} job")
        return match.group(1)

    def test_run_name_distinguishes_empty_tag_rehearsals_from_tag_runs(self):
        run_name = re.search(r"(?m)^run-name: (.+)$", self.release).group(1)
        self.assertIn("github.event_name == 'workflow_dispatch'", run_name)
        self.assertIn("inputs.tag == ''", run_name)
        self.assertIn("format('Release rehearsal {0}', github.sha)", run_name)
        self.assertIn("format('Release tag {0} ({1})'", run_name)
        self.assertIn("inputs.tag || github.ref_name", run_name)

    def test_release_gate_precedes_all_archive_builds(self):
        gate_block = self.job("release-gate")
        self.assertIn("actions: read", gate_block)
        self.assertIn("require_release_rehearsal.py", gate_block)
        self.assertIn("require_release_notes.py", gate_block)
        self.assertIn("require_unpublished_release.py", gate_block)
        self.assertIn("if: env.TAG != ''", gate_block)
        qualify = self.job("qualify")
        self.assertRegex(qualify, r"needs:.*release-gate")
        self.assertIn("build-release.sh", qualify)
        archives = self.job("archives")
        self.assertRegex(archives, r"needs: qualify")

    def test_publish_uses_checked_in_notes_for_new_and_existing_drafts(self):
        publish = self.job("publish")
        self.assertIn("docs/releases/$TAG.md", publish)
        self.assertIn("--notes-file", publish)
        self.assertIn("gh release edit", publish)
        self.assertNotIn("--generate-notes", publish)
        self.assertIn("isDraft", publish)


if __name__ == "__main__":
    unittest.main()