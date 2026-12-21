# Arithmetic checks

Run the commands below **from this directory**. Python 3.10 or newer suffices for the short checks. The long calculations were run here with 64-bit Python 3.12.16, gmpy2 2.3.2, GMP 6.3.0 and NumPy 2.3.5. The C cross-check used GCC 16.2.0.

## Quick checks without downloads

~~~sh
python verify_example.py
python verify_release.py
~~~

[verify_example.py](verify_example.py) reads [primes.json](primes.json). For every prime $P>2$ the recorded factors multiply to $P-1$ and have already been certified. A witness $g$ satisfies $g^{P-1}=1$ modulo $P$ and $g^{(P-1)/r}\ne1$ modulo $P$ for each prime $r\mid P-1$. Its order is therefore $P-1$. Together with the base prime 2 the check covers 51 primes. The [record](example.txt) contains the complete 118-digit integer, the excess and the endpoint values for the progression.

[verify_release.py](verify_release.py) checks the [manifest](../SHA256SUMS), matches all proof sources and named axiom reports to the [record](../lean/verification.txt), and runs the following tests. For a fresh Lean run see [the proof guide](../lean/README.md). File hashes detect inconsistent copies. They do not authenticate the origin of a replacement manifest.

| Command | Check |
| --- | --- |
| `python -B test_examples.py` | [Eight tests](example-tests.txt), including altered prime certificates, cube-root boundaries and the output of [check_exception.py](check_exception.py). The latter has [1,143 interval hits through 10,000](exceptions.txt), none satisfying divisibility. |
| `python check_subsets.py` | [Direct subset sums](subsets.txt) give 125 weird pairs for $1\le k\le8$, including 31 with $a\ge q$. The script tests the $k=11$ counterexample in the same way. |
| `python check_small.py` | [Direct search](small.txt) for $a\ge q$ and $a\ge F(T)$ at $1\le k\le13$. The sole hit is equality at $k=8$. |
| `python check_digits.py 10000 --bits 8 --plain` | [Short digit test](narrow-test.txt). The deliberately short windows retain 286 indices for exact division. All 6,667 noncube indices in this range also undergo direct checks. The software banner differs when using plain Python. |

The subset check uses the elementary range $M<p<2M$ and $q<M(p+1)/(p-M)$ from positive excess and the proof on [page 2](../Iannucci.pdf#page=2). For each prime pair it lists the actual proper divisors. It starts with just sum zero reachable. On reading divisor $d$ it shifts the bit set of reachable sums left by $d$ and takes the union with the old set. Only sums up to $a$ matter, by complementation. This check does not use the residue criterion.

The search through 13 uses $q\le M(p+1)/(x+1)$ for $x=p-M$, the stronger restriction $a\ge F(T)$ and $J|q-Lp|\le x-2$. It checks every relevant remainder after trial division. The sign comparison uses the product over the three cube roots of $2^{k+1}$ on [page 7](../Envelope.pdf#page=7). The two equality examples at $k=8,17$ also have [Lean proofs](../lean/Equality.lean).

## Full calculations

Use a Python environment with the [pinned requirements](requirements.txt). The last command calls a C11 compiler named `gcc`, or the executable specified by `CC`. It builds [rolling.c](rolling.c) in a temporary directory. The compiler is only needed for this cross-check.

~~~sh
python -m pip install -r requirements.txt
python check_digits.py 100000000
python recheck_digits.py 100000000
python check_shifts.py 100000000
python crosscheck_shifts.py 100000000
~~~

Each command takes an **inclusive maximum $k$**. The results below concern $1\le k\le100\,000\,000$. These are arithmetic tests on possible exponents. They do not enumerate all prime pairs in that range.

### Digit extraction

Put $n=k+1$, $T=2^{n/3}$ and $R=\lfloor T\rfloor$. For $n=3m+s$ with $s=1,2$, the binary expansions of $T$ and $T^2$ are those of $2^{s/3}$ and $2^{(3-s)/3}$ shifted left by $m$ and $2m+s-1$ bits respectively. All root tables certify their first $P$ fractional bits by checking $A^3<2^{3P+i}<(A+1)^3$ for $i=1,2$.

Take $Q=2^d$, $E=\lfloor Q\{T\}\rfloor$ and $G=\lfloor Q\{T^2\}\rfloor$, with braces for the fractional part. For offset $j$ let $L=R+j$. The key identity in [equation (12)](../Envelope.pdf#page=7) is

$$ \frac{2(2^n-1+b)}{L}=3T^2-L^2+3(T-L)^2+\frac{2((T-L)^3+b-1)}{L}. $$

Whenever $L$ divides $2^n-1+b$ the left side is an integer. The last term is small for $L\ge Q$. Each test below first handles a short range by direct division so that this inequality is valid throughout the accelerated part.

### Leading term

A failure of $a<M^{5/3}$ with $a\ge q$ forces the candidate condition in [Gaps, equation (2)](../Gaps.pdf). Here $j=b=0$. An integer must lie between $3(GQ+E^2)/Q^2-2/Q$ and $3(GQ+E^2)/Q^2+9/Q$. The last term of the identity is in $[-2/Q,0]$ and rounding the two positive terms down costs at most $9/Q$.

- [check_digits.py](check_digits.py) uses 40-bit windows and [little-endian tables](digits.txt). It checks all digit pairs directly through $k=10\,000$, and all surviving indices by division. The power-of-two cube indices are excluded analytically.
- [recheck_digits.py](recheck_digits.py) uses Newton iteration, big-endian words, a symmetric 32-bit test with radius $12/Q$ and [exact checks](recheck.txt). At common precision the root hashes agree with the first implementation.

The only noncube index with $R\ge2$ and $R\mid2^n-1$ is $n=28$. It gives $R=645$ and $w=154<R$, outside the necessary range.

### Second-order bound

For $k\ge14$ with $3\nmid n$, the [localization lemma](../Envelope.pdf#page=3) allows four offsets $j=-1,0,1,2$ and six shifts $b=0,\ldots,5$. The distance from $3(GQ+(E-jQ)^2)/Q^2$ to an integer must be at most $40/Q$ for a divisor to survive. This accounts for both signs of $T-L$.

- [check_shifts.py](check_shifts.py) takes the floor after multiplying by $Q=2^{40}$, then reduces modulo $Q$. Splitting $E$ into two 20-bit halves keeps the products in range. The $3j^2Q$ term is zero modulo $Q$. [The record](shifts.txt) includes 288 offsets checked directly below $n=123$ and 4,096 direct comparisons of the high parts. No larger offset survived the 40-bit test.
- [crosscheck_shifts.py](crosscheck_shifts.py) uses 32-bit rolling windows from $n=100$ onward. In C, unsigned arithmetic reduces the numerator modulo $2^{64}=Q^2$. [The record](crosscheck.txt) lists four additional large offsets retained by this wider test. Direct division rejected all four.

Both implementations cover 266,666,632 pairs $(n,j)$. Only $(n,j,b)=(17,-1,4),(28,0,0)$ pass division. The remaining conditions rule out both cases. See [the argument on page 6](../Envelope.pdf#page=6) and [the two Lean exclusions](../lean/Survivors.lean). For $3\mid n$ with $k\ge14$ the [integral theorem](../lean/Cube.lean) applies instead.

The implementations share the mathematical reduction and GMP. They were run on one machine. The [unshifted](../lean/DigitTest.lean) and [shifted](../lean/ShiftedTest.lean) arithmetic implications have Lean proofs. Implementations, iteration coverage and outputs need computational review.
