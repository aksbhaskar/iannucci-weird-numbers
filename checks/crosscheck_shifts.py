"""Independent 32-bit rolling-window check of the shifted divisions.

Run 'python crosscheck_shifts.py 100000000' with gmpy2 and a C11 compiler.
Uses integer Newton roots and C unsigned arithmetic. The NumPy 40-bit
implementation in check_shifts.py is not imported.
"""
from pathlib import Path
import hashlib
import os
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory

import gmpy2 as g


def require(flag, what):
    if not flag:
        raise ArithmeticError(what)


def root(s, m):
    # Compute the floor of 2^(m+s/3) by doubling precision. Each upper
    # bound is checked by Newton termination and the final cube bracket.
    y, k = g.mpz(1), 0
    while k < m:
        h = min(m, max(32, 2*k-4))
        a = g.mpz(1) << (3*h+s)
        y = (y+1) << (h-k)
        while True:
            yy = (2*y+a//(y*y))//3
            if yy >= y:
                break
            y = yy
        require(y**3 < a < (y+1)**3, "Newton bracket")
        k = h
    return y


def check(limit):
    require(10000 <= limit < 1000000000, "expected 10000 <= limit < 10^9")
    print("Python", platform.python_version(), "gmpy2", g.version(), g.mp_version())
    print("Checking 14 <= k <=", limit, "at noncube indices")
    N = limit+1
    candidates = []
    for n in range(15, 100):
        if n%3:
            candidates.extend((n,j) for j in range(-1,3))
    prefix = len(candidates)
    nbytes = (2*N//3+32)//8+1
    precision = nbytes*8-1
    with TemporaryDirectory(prefix="shift-") as tmp:
        path = Path(tmp)
        binary = path/("rolling.exe" if os.name=="nt" else "rolling")
        compiler = os.environ.get("CC", "gcc")
        print(subprocess.check_output([compiler,"--version"], text=True).splitlines()[0])
        subprocess.run([compiler,"-std=c11","-O3","-Wall","-Wextra","-Werror",
                        str(Path(__file__).with_name("rolling.c")),"-o",str(binary)],check=True)
        paths = []
        for s in (1,2):
            data = root(s, precision).to_bytes(nbytes, "big")
            print("root", s, "at", precision, "bits, SHA-256 (big endian):",
                  hashlib.sha256(data).hexdigest(), flush=True)
            p = path/f"root{s}.bin"
            p.write_bytes(data)
            paths.append(str(p))
        lines = subprocess.check_output(
            [str(binary), str(N),str(nbytes),*paths],text=True,encoding="ascii").splitlines()
    seen = set()
    total = None
    for line in lines:
        kind,*fields = line.split()
        if kind=="C":
            require(total is None, "repeated total")
            total = int(fields[0])
        elif kind=="W":
            n,E,F = map(int,fields)
            require(n not in seen, "repeated digit test")
            seen.add(n)
            for k,y in ((n,E),(2*n,F)):
                a = g.mpz(1) << (k+96)
                val = g.iroot(a,3)[0]
                require(val**3<a<(val+1)**3 and int(val % (1<<32))==y, "word check")
        elif kind=="H":
            n,j = map(int,fields)
            require(100<=n<=N and n%3 and -1<=j<=2, "unexpected offset")
            candidates.append((n,j))
        else:
            raise ArithmeticError("unexpected C output")
    require(seen == {n for n in range(100,10002) if n%3}, "prefix digits")
    require(total+prefix == 4*(N-N//3-10), "coverage")
    print("Direct comparisons of 32-bit word pairs:", len(seen))
    print("Total offset checks:", total+prefix)
    print("Surviving offsets above n=99:", sorted(candidates[prefix:]), flush=True)
    kept = []
    for n,j in sorted(candidates):
        a = g.mpz(1) << n
        R = g.iroot(a,3)[0]
        require(R**3<a<(R+1)**3, "direct bracket")
        r = R+j
        b = int((1-a) % r)
        if b <= 5:
            kept.append((n,j,b))
    print("Shifted divisors (n,j,b):",kept)
    require(kept == [(17,-1,4),(28,0,0)], "review the survivor list")
    print("PASS. The complete list agrees with the 40-bit computation.")


if __name__=="__main__":
    check(int(sys.argv[1]) if len(sys.argv)>1 else 100_000_000)
