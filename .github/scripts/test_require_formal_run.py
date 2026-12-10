"""End-to-end tests for require-formal-run.sh with a fake gh on PATH."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import textwrap
import time
import unittest

SCRIPT = Path(__file__).resolve().parent / "require-formal-run.sh"
SHA = "a" * 40

FAKE_GH = textwrap.dedent(
    """
    #!/usr/bin/env python3
    import json
    import os
    import sys

    with open(os.environ["FAKE_GH_ARGS"], "a", encoding="utf-8") as handle:
        handle.write(json.dumps(sys.argv[1:]) + "\\n")

    with open(os.environ["FAKE_GH_COUNT"], encoding="utf-8") as handle:
        count = int(handle.read().strip() or "0")
    with open(os.environ["FAKE_GH_STATE"], encoding="utf-8") as handle:
        responses = json.load(handle)

    response = responses[min(count, len(responses) - 1)]
    with open(os.environ["FAKE_GH_COUNT"], "w", encoding="utf-8") as handle:
        handle.write(str(count + 1))
    if isinstance(response, dict):
        sys.stderr.write(response.get("stderr", "gh: simulated failure\\n"))
        sys.exit(response.get("exit_code", 1))
    json.dump(response, sys.stdout)
    """
).lstrip()


def make_run(run_id, status, conclusion):
    return {
        "databaseId": run_id,
        "status": status,
        "conclusion": conclusion,
    }


class RequireFormalRunTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        self.bin_dir = root / "bin"
        self.bin_dir.mkdir()
        self.state = root / "responses.json"
        self.count = root / "count"
        self.args = root / "args"
        gh = self.bin_dir / "gh"
        gh.write_text(FAKE_GH, encoding="utf-8")
        gh.chmod(0o755)

    def run_gate(
        self,
        responses,
        timeout="2",
        poll="0.05",
        list_attempts="5",
        list_retry="0.05",
    ):
        self.state.write_text(json.dumps(responses), encoding="utf-8")
        self.count.write_text("0", encoding="utf-8")
        self.args.write_text("", encoding="utf-8")
        env = os.environ.copy()
        env.update(
            {
                "PATH": f"{self.bin_dir}{os.pathsep}{env['PATH']}",
                "GITHUB_REPOSITORY": "owner/repo",
                "GITHUB_SHA": SHA,
                "FORMAL_WORKFLOW": "formal.yml",
                "FORMAL_GATE_TIMEOUT_SECONDS": timeout,
                "FORMAL_GATE_POLL_SECONDS": poll,
                "FORMAL_GATE_LIST_ATTEMPTS": list_attempts,
                "FORMAL_GATE_LIST_RETRY_SECONDS": list_retry,
                "FAKE_GH_STATE": str(self.state),
                "FAKE_GH_COUNT": str(self.count),
                "FAKE_GH_ARGS": str(self.args),
            }
        )
        start = time.monotonic()
        result = subprocess.run(
            [str(SCRIPT)], env=env, text=True, capture_output=True, timeout=10
        )
        elapsed = time.monotonic() - start
        self.assertLess(elapsed, 3.0, "test case took longer than 3 seconds")
        return result

    def calls(self):
        return int(self.count.read_text(encoding="utf-8").strip() or "0")

    def test_success(self):
        result = self.run_gate([[make_run(1, "completed", "success")]])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("SUCCESS", result.stdout)
        self.assertIn(SHA, result.stdout)
        self.assertEqual(self.calls(), 1)
        args = json.loads(self.args.read_text(encoding="utf-8").splitlines()[0])
        self.assertEqual(args[:2], ["run", "list"])
        self.assertIn("--repo", args)
        self.assertIn("owner/repo", args)
        self.assertIn("--commit", args)
        self.assertIn(SHA, args)
        self.assertIn("--workflow", args)
        self.assertIn("formal.yml", args)
        self.assertIn("status,conclusion,databaseId", args)

    def test_terminal_failure(self):
        result = self.run_gate([[make_run(7, "completed", "failure")]])
        self.assertEqual(result.returncode, 1)
        self.assertIn("FAILURE", result.stderr)
        self.assertIn("conclusion=failure", result.stderr)
        self.assertEqual(self.calls(), 1)

    def test_cancelled(self):
        result = self.run_gate([[make_run(8, "completed", "cancelled")]])
        self.assertEqual(result.returncode, 1)
        self.assertIn("FAILURE", result.stderr)
        self.assertIn("conclusion=cancelled", result.stderr)
        self.assertEqual(self.calls(), 1)

    def test_empty_then_success(self):
        result = self.run_gate(
            [[], [make_run(2, "completed", "success")]], poll="0.05"
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("SUCCESS", result.stdout)
        self.assertGreaterEqual(self.calls(), 2)

    def test_in_progress_then_success(self):
        result = self.run_gate(
            [
                [make_run(3, "in_progress", None)],
                [make_run(3, "completed", "success")],
            ],
            poll="0.05",
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("SUCCESS", result.stdout)
        self.assertGreaterEqual(self.calls(), 2)

    def test_transient_list_failure_then_success(self):
        result = self.run_gate(
            [
                {
                    "exit_code": 1,
                    "stderr": "gh: HTTP 503: Service Unavailable\n",
                },
                [make_run(10, "completed", "success")],
            ],
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("SUCCESS", result.stdout)
        self.assertGreaterEqual(self.calls(), 2)
        self.assertIn("HTTP 503", result.stderr)
        self.assertIn("retrying", result.stderr)

    def test_list_failure_exhausts_attempts(self):
        result = self.run_gate(
            [
                {
                    "exit_code": 1,
                    "stderr": "gh: HTTP 503: Service Unavailable\n",
                }
            ],
            list_attempts="3",
        )
        self.assertEqual(result.returncode, 1)
        self.assertIn("after 3 attempt(s)", result.stderr)
        self.assertEqual(self.calls(), 3)

    def test_timeout_while_in_progress(self):
        result = self.run_gate(
            [[make_run(4, "in_progress", None)]], timeout="1", poll="0.05"
        )
        self.assertEqual(result.returncode, 1)
        self.assertIn("TIMEOUT", result.stderr)
        self.assertGreaterEqual(self.calls(), 2)

    def test_success_among_multiple_runs(self):
        result = self.run_gate(
            [
                [
                    make_run(5, "completed", "failure"),
                    make_run(6, "completed", "success"),
                    make_run(9, "in_progress", None),
                ]
            ]
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("SUCCESS", result.stdout)
        self.assertEqual(self.calls(), 1)


if __name__ == "__main__":
    unittest.main()
