"""Tests for the pre-build published-release immutability guard."""
import contextlib
import io
import json
import subprocess
import unittest
from unittest.mock import patch

import require_unpublished_release as gate


def api_result(status, payload, returncode=None, reason="Status"):
    body = payload if isinstance(payload, str) else json.dumps(payload)
    stdout = (
        f"HTTP/2.0 {status} {reason}\r\n"
        "Content-Type: application/json; charset=utf-8\r\n"
        f"\r\n{body}"
    )
    if returncode is None:
        returncode = 0 if 200 <= status < 300 else 1
    return subprocess.CompletedProcess(
        args=["gh", "api"], returncode=returncode, stdout=stdout,
        stderr="" if returncode == 0 else f"gh: HTTP {status}")


class ReleaseStateTests(unittest.TestCase):
    def test_404_means_no_release(self):
        self.assertEqual(
            gate.release_state(api_result(404, {"message": "Not Found"})), "missing")

    def test_existing_draft_may_be_rebuilt(self):
        self.assertEqual(
            gate.release_state(api_result(200, {"draft": True})), "draft")

    def test_published_release_is_rejected(self):
        self.assertEqual(
            gate.release_state(api_result(200, {"draft": False})), "published")

    def test_api_errors_fail_closed(self):
        for status in (401, 403, 429, 500, 502, 503):
            with self.subTest(status=status):
                with self.assertRaises(gate.ReleaseLookupError):
                    gate.release_state(api_result(status, {"message": "error"}))

    def test_network_failure_without_http_status_fails_closed(self):
        result = subprocess.CompletedProcess(
            args=["gh", "api"], returncode=1, stdout="", stderr="network unreachable")
        with self.assertRaises(gate.ReleaseLookupError):
            gate.release_state(result)

    def test_success_without_http_headers_fails_closed(self):
        result = subprocess.CompletedProcess(
            args=["gh", "api"], returncode=0, stdout='{"draft": false}', stderr="")
        with self.assertRaises(gate.ReleaseLookupError):
            gate.release_state(result)

    def test_success_with_malformed_json_fails_closed(self):
        with self.assertRaises(gate.ReleaseLookupError):
            gate.release_state(api_result(200, "not json"))

    def test_success_without_boolean_draft_fails_closed(self):
        with self.assertRaises(gate.ReleaseLookupError):
            gate.release_state(api_result(200, {"draft": "false"}))


class FetchTests(unittest.TestCase):
    def test_query_uses_the_release_by_tag_endpoint_and_includes_headers(self):
        result = api_result(404, {"message": "Not Found"})
        with patch.object(gate.subprocess, "run", return_value=result) as call:
            self.assertIs(gate.fetch_release("owner/repo", "v0.1.0"), result)
        command = call.call_args.args[0]
        self.assertEqual(command[:4], ["gh", "api", "--method", "GET"])
        self.assertIn("--include", command)
        self.assertIn("repos/owner/repo/releases/tags/v0.1.0", command)
        self.assertFalse(call.call_args.kwargs["check"])


class MainTests(unittest.TestCase):
    def run_gate(self, result):
        stdout, stderr = io.StringIO(), io.StringIO()
        with patch.object(gate, "fetch_release", return_value=result), \
                contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
            status = gate.main(["--repo", "owner/repo", "--tag", "v0.1.0"])
        return status, stdout.getvalue(), stderr.getvalue()

    def test_published_release_fails(self):
        status, _, stderr = self.run_gate(api_result(200, {"draft": False}))
        self.assertEqual(status, 1)
        self.assertIn("already names a published", stderr)
        self.assertIn("immutable", stderr)

    def test_draft_release_passes(self):
        status, stdout, _ = self.run_gate(api_result(200, {"draft": True}))
        self.assertEqual(status, 0)
        self.assertIn("existing draft", stdout)

    def test_missing_release_passes(self):
        status, stdout, _ = self.run_gate(api_result(404, {"message": "Not Found"}))
        self.assertEqual(status, 0)
        self.assertIn("has no GitHub release", stdout)

    def test_api_error_fails_closed(self):
        status, _, stderr = self.run_gate(api_result(500, {"message": "boom"}))
        self.assertEqual(status, 2)
        self.assertIn("could not determine", stderr)


if __name__ == "__main__":
    unittest.main()