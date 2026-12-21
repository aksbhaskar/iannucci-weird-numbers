"""Boundary and negative tests. Run python -B test_examples.py from this folder."""

import contextlib
import io
import json
from math import isqrt
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import check_exception
import verify_example

ROOT = Path(__file__).resolve().parent


def prime_by_division(n):
    return n > 1 and all(n % d != 0 for d in range(2, isqrt(n) + 1))


class ExampleChecks(unittest.TestCase):
    def test_small_example(self):
        """With a < q, only the remainder for j=0 is relevant."""
        k, p, q = 11, 4099, 3368353
        self.assertTrue(prime_by_division(p) and prime_by_division(q))
        M = (1 << (k+1))-1
        n = (1 << k)*p*q
        a = M*(p+1)*(q+1)-2*n
        self.assertEqual((M, a, a//q, a % p), (4095, 3316088, 0, 4096))
        self.assertTrue(0 < a < q and a % p > M)
        self.assertTrue(3*a < (M+1)*(M+2))
        self.assertTrue(a**3 > 8*M**5)

    def test_large_example(self):
        result = io.StringIO()
        with contextlib.redirect_stdout(result):
            verify_example.main()
        self.assertEqual(result.getvalue(), (ROOT / "example.txt").read_text(encoding="ascii"))
        fields = dict(s.split(" = ") for s in result.getvalue().splitlines() if " = " in s)
        n, p, q, a, M, j = (int(fields[t]) for t in ["n", "p", "q", "a", "M", "J"])
        self.assertEqual(len(str(n)), 118)
        self.assertEqual(n, (1 << 116)*p*q)
        self.assertEqual(a, M*(M+1)-(p-M)*(q-M))
        self.assertTrue(q <= a)
        self.assertEqual(j, 549755813414)
        for offset in (0, 1, j-1, j):
            self.assertGreater((a-offset*q) % p, M)
        self.assertLess(a-(j+1)*q, 0)
        self.assertLess(a**3, M**5)
        self.assertLess(999999999**3*M**5, a**3*10**27)

    def check_rejection(self, edit, pattern):
        nodes = json.loads((ROOT / "primes.json").read_text(encoding="ascii"))
        edit(nodes)
        # All deliberately altered copies live in an isolated temporary folder.
        with tempfile.TemporaryDirectory() as path:
            fake = Path(path) / "primes.json"
            fake.write_text(json.dumps(nodes), encoding="ascii")
            with patch.object(verify_example, "__file__", str(fake.with_suffix(".py"))):
                with self.assertRaisesRegex(ArithmeticError, pattern):
                    verify_example.main()

    def test_incomplete_factorization(self):
        self.check_rejection(lambda tree: tree["3"][1].pop(), "incomplete factorization")

    def test_inadequate_order(self):
        # 2^6 = 1 modulo 7 but 2 already has order 3.
        self.check_rejection(lambda tree: tree["7"].__setitem__(0, "2"), "order too small")

    def test_missing_subcertificate(self):
        self.check_rejection(lambda tree: tree.pop("3"), "uncertified factor")

    def test_bad_root(self):
        self.check_rejection(lambda tree: tree["3"].__setitem__(0, "1"), "witness range")

    def test_cube_root_boundaries(self):
        for r in [*range(2, 260), 2**39, 2**503+1]:
            for shift, expected in [(-1, r-1), (0, r), (1, r)]:
                self.assertEqual(check_exception.icbrt(r**3+shift), expected)

    def test_window_transcript(self):
        result = io.StringIO()
        with contextlib.redirect_stdout(result):
            self.assertEqual(check_exception.check(10000), 0)
        self.assertEqual(result.getvalue(), (ROOT / "exceptions.txt").read_text(encoding="ascii"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
