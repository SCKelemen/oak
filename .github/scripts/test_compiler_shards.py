"""Unit tests for compiler shard ledger wiring (G1 items 4-5)."""
import contextlib
import io
import os
import sys
import tempfile
import unittest
from unittest import mock

import compiler_shards

# One name per shard, plus the non-Test inventory kinds, so every shard is
# non-empty and every name has exactly one owner.
INVENTORY = [
    "TestE2EArray",                    # e2e-a-j
    "TestE2EKernel",                   # e2e-k-r
    "TestE2EStdlibText",               # e2e-stdlib-text
    "TestE2EStdlibFloat",              # e2e-stdlib-rest-a-f
    "TestE2EStdlibMath",               # e2e-stdlib-rest-g-z
    "TestE2EStdSomething",             # e2e-stdlib-rest-g-z
    "TestE2EStorage",                  # e2e-s-z
    "TestAArch64",                     # compiler-rest-a-am
    "TestDifferentialCorpus",          # compiler-rest-c-m
    "ExampleCompilation",              # compiler-rest-a-nz-b
    "FuzzCheck",                       # compiler-rest-a-nz-b
    "TestNativeBlake3",                # compiler-rest-n-z
    "TestTimehostCompilesEverywhere",  # compiler-rest-n-z
    "Test_Extra",                      # compiler-rest-n-z
]


class LedgerLaneTests(unittest.TestCase):
    def test_lane_is_the_ci_prefixed_shard(self):
        for shard in compiler_shards.SHARDS:
            with self.subTest(shard=shard):
                self.assertEqual(compiler_shards.ledger_lane(shard),
                                 "ci-" + shard)

    def test_lanes_are_unique(self):
        lanes = [compiler_shards.ledger_lane(shard)
                 for shard in compiler_shards.SHARDS]
        self.assertEqual(len(lanes), len(set(lanes)))


class LedgerEnablementTests(unittest.TestCase):
    def run_shard(self, shard, ledger_dir):
        with mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop("OAK_TEST_LEDGER_DIR", None)
            if ledger_dir is not None:
                os.environ["OAK_TEST_LEDGER_DIR"] = ledger_dir
            with mock.patch.object(compiler_shards, "live_inventory",
                                   return_value=list(INVENTORY)), \
                    mock.patch.object(compiler_shards, "run_with_ledger") as ledger, \
                    mock.patch.object(compiler_shards.subprocess, "run") as plain, \
                    mock.patch.object(sys, "argv",
                                      ["compiler_shards.py", shard]), \
                    contextlib.redirect_stdout(io.StringIO()):
                compiler_shards.main()
        return ledger, plain

    def test_every_compiler_shard_ledgers_when_the_dir_is_set(self):
        for shard, (pattern, timeout) in compiler_shards.SHARDS.items():
            with self.subTest(shard=shard):
                ledger, plain = self.run_shard(shard, "/tmp/ledger")
                ledger.assert_called_once_with(
                    shard, pattern, timeout, "/tmp/ledger", "ci-" + shard)
                plain.assert_not_called()

    def test_unset_dir_keeps_the_plain_go_test_path(self):
        shard = "compiler-rest-n-z"
        pattern, timeout = compiler_shards.SHARDS[shard]
        ledger, plain = self.run_shard(shard, None)
        ledger.assert_not_called()
        plain.assert_called_once_with(
            ["go", "test", "-v", "-race", "-timeout", timeout,
             "./compiler", "-run", pattern], check=True)

    def test_empty_dir_keeps_the_plain_go_test_path(self):
        shard = "compiler-rest-a-am"
        ledger, plain = self.run_shard(shard, "")
        ledger.assert_not_called()
        self.assertTrue(plain.called)


class RunWithLedgerTests(unittest.TestCase):
    def test_reducer_gets_the_shard_lane_and_a_shard_named_ledger(self):
        process = mock.Mock()
        process.stdout = io.StringIO("")
        process.wait.return_value = 0
        with tempfile.TemporaryDirectory() as directory, \
                mock.patch.dict(os.environ,
                                {"OAK_TEST_LEDGER_COMMIT": "a" * 40},
                                clear=False), \
                mock.patch.object(compiler_shards.subprocess, "Popen",
                                  return_value=process), \
                mock.patch.object(compiler_shards.subprocess, "run") as reducer, \
                contextlib.redirect_stdout(io.StringIO()):
            compiler_shards.run_with_ledger(
                "compiler-rest-n-z", "^Test[^A-M]", "90m", directory,
                "ci-compiler-rest-n-z")
            ledger_path = os.path.join(
                directory, "test-ledger-compiler-rest-n-z.jsonl")
            self.assertTrue(os.path.exists(ledger_path))
            argv = reducer.call_args.args[0]
            self.assertEqual(argv[argv.index("--lane") + 1],
                             "ci-compiler-rest-n-z")
            self.assertEqual(argv[argv.index("--commit") + 1], "a" * 40)


if __name__ == "__main__":
    unittest.main()
