"""Standalone integer verification of the k = 116 example.
Uses only the Python standard library. Reads the Lucas (Pratt) proof tree
in primes.json. No probable-prime tests, random inputs, or network access.
"""
import json
from math import prod
from pathlib import Path


def verify(condition, description):
    if not condition:
        raise ArithmeticError(description)


def certify():
    nodes = json.loads(Path(__file__).with_name("primes.json").read_text(encoding="ascii"))
    proved = {2}
    for n in sorted(map(int, nodes)):
        root, factors = nodes[str(n)]
        root = int(root)
        factors = list(map(int, factors))
        verify(n > 2 and 1 < root < n, "witness range")
        verify(set(factors) <= proved, "uncertified factor")
        verify(prod(factors) == n - 1, "incomplete factorization")
        verify(pow(root, n - 1, n) == 1, "wrong power")
        for r in set(factors):
            verify(pow(root, (n - 1) // r, n) != 1, "order too small")
        # The witness has order n-1 in the group of units. Hence n is prime.
        proved.add(n)
    return proved


def main():
    primes = certify()
    m, h, k = 2**39, 472, 116
    M = 2**(k + 1) - 1
    p = m**3 + m**2 + 1 + h
    q = (m - 1) * p + m
    verify(p in primes and q in primes and M < p < q, "prime inputs")
    verify(len(primes) == 51, "certificate count")
    n = (2**k) * p * q
    a = M * (p + 1) * (q + 1) - 2 * n
    verify(M < a < p * q, "excess range")
    x, J = p - M, a // q
    i = a // p + 1
    t, u = i * p - a, q % p
    verify(0 < t < x and 0 < t + J * u < x, "endpoints")
    verify(len(str(n)) == 118 and J == 549755813414, "example parameters")
    verify(a < m**5 - m**4 - 4*m**3 + 2*m**2 - 2*m - 4, "second-order bound")
    # For each 0 <= j <= J, the distance from a-jq to the next
    # multiple of p is t+j*u in (0,x). Its remainder exceeds M.
    verify(3 * a < M * (M + 3) and a**3 < M**2 * p**3, "bounds")
    verify((10**9 * a)**3 > 999999999**3 * M**5, "lower ratio")
    verify(a**3 < M**5, "upper ratio")
    print(f"PASS. {len(primes)} certified primes including 2.")
    for key, value in (("k", k), ("M", M), ("p", p), ("q", q), ("n", n),
                       ("a", a), ("J", J), ("x", x), ("i", i), ("t", t),
                       ("u", u), ("t+Ju", t + J * u)):
        print(f"{key} = {value}")
    print("Weird.  0.999999999 < a / M^(5/3) < 1.")


if __name__ == "__main__":
    main()
