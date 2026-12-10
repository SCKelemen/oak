"""Validation tests for checked-in release notes."""
import contextlib
import io
from pathlib import Path
import tempfile
import unittest

import require_release_notes as notes


class ReleaseNotesTests(unittest.TestCase):
    def check(self, content=None, tag="v0.1.0"):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            path = root / "docs" / "releases" / f"{tag}.md"
            if content is not None:
                path.parent.mkdir(parents=True)
                path.write_text(content, encoding="utf-8")
            stdout, stderr = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
                status = notes.main(["--root", str(root), "--tag", tag])
            return status, stdout.getvalue(), stderr.getvalue(), path

    def test_missing_notes_fail(self):
        status, _, stderr, path = self.check()
        self.assertEqual(status, 1)
        self.assertIn("is missing", stderr)
        self.assertIn(str(path), stderr)

    def test_empty_notes_fail(self):
        status, _, stderr, _ = self.check("")
        self.assertEqual(status, 1)
        self.assertIn("is empty", stderr)

    def test_whitespace_only_notes_fail(self):
        status, _, stderr, _ = self.check(" \n\t\n")
        self.assertEqual(status, 1)
        self.assertIn("is empty", stderr)

    def test_present_notes_pass(self):
        status, stdout, _, path = self.check("# Oak v0.1.0\n")
        self.assertEqual(status, 0)
        self.assertIn(str(path), stdout)
        self.assertIn("present and nonempty", stdout)

    def test_notes_path_is_docs_releases_tag_markdown(self):
        self.assertEqual(
            notes.notes_path("v1.2.3", "/repo"),
            Path("/repo/docs/releases/v1.2.3.md"))


if __name__ == "__main__":
    unittest.main()