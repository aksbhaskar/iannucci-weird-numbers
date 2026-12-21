# Checking the formal proofs

## Reproduce the verification

Install Git, Python 3.10 or newer, and [elan](https://lean-lang.org/install/). Run the following from the repository root.

~~~sh
cd lean
python verify.py
~~~

The first run can download Lean and the pinned packages. The script asks Lake for the Mathlib cache of the imported modules, builds the 25 local modules in a fresh temporary directory with warnings treated as errors, checks the reported axioms, and runs `leanchecker -v` on each module. A successful run ends with

~~~text
PASS. All 25 modules compiled. All 130 axiom reports and all replays passed.
~~~

The 130 reports include supporting lemmas and alternative formulations. They allow only `propext`, `Classical.choice` and `Quot.sound`. Each source file is hashed before and after compilation. The list of modules in [verify.py](verify.py) also specifies the declarations for which reports are required.

- [lean-toolchain](lean-toolchain) selects Lean **4.29.0**.
- [lakefile.toml](lakefile.toml) declares the targets. [lake-manifest.json](lake-manifest.json) locks Mathlib at `8a178386ffc0f5fef0b77738bb5449d50efeea95` and pins the other eight packages. [revisions.txt](revisions.txt) is the short list.
- With a populated Lake environment use `python verify.py --skip-cache`. With the pinned dependency libraries already on `LEAN_PATH`, use `python verify.py --in-lean-env`. Keep earlier builds of the proof modules out of that path.

The [recorded run](verification.txt) used the last command on 64-bit Windows. The nine dependency checkouts matched their pinned commits and had no tracked changes. Only their existing library directories were supplied to Lean. All local proof objects were produced anew. A separate copy passed `lake check-build` and resolved the imports of `Weird.lean` with local overrides for the same nine checkouts. This tests a prepared environment. The original Windows setup needed a manual download of Mathlib cache files when its client failed. The cache and Lean binaries are excluded from the release.

## Which theorems to read

All declarations below are in the `Iannucci` namespace.

### The main paper and the first refinement

Start at [ReadBack.lean, line 11](ReadBack.lean#L11). The hypotheses use an explicit sum over proper divisors and exclude every subset summing to the number. The excess is computed from all divisors, with subtraction in the integers. The first bound precedes the extra premise $q\le a$. The strict comparisons involving fractional powers are expressed by cubing positive quantities.

| Files | What to inspect |
| --- | --- |
| [Weird](Weird.lean) | `Weird`, `bound` and `conjecture_six`. The last states Iannucci’s original inequality. The formal proof derives a short list of possible signed steps and excludes them individually. |
| [Remainders](Remainders.lean), [Shortlist](Shortlist.lean) | `exact_test` checks the remainder criterion in both directions. `Gap.recover` and `endpoint_suffices` give the search and endpoint reductions. |
| [Quotient](Quotient.lean) | `Gap.quotient` recovers Yu’s estimate and `Weird.subquadratic` gives $a^3<M^2p^3$ when $a\ge q$. |
| [Lucas](Lucas.lean), [Example116](Example116.lean) | Certificates for the large primes and proofs of weirdness, the 118-digit value and the ratio. The [small](ReadBack.lean#L122) and [large](ReadBack.lean#L139) examples are restated using the divisor sum. |
| [Negative](Negative.lean), [Steps](Steps.lean), [Comparison](Comparison.lean), [Power](Power.lean) | Negative and nonnegative cases for $D$, integer comparisons for $L$ and $J+1$, and conversion from a polynomial to a power bound. |
| [Refinement](Refinement.lean), [Parameters](Parameters.lean) | `Weird.refinement` proves $a^3<M^5+aM^3$ and gives necessary conditions for $a^3\ge M^5$. `Weird.cube_index` excludes such a case for $3\mid k+1$. `from_parameters` proves the converse construction under the stated primality assumptions. |

### The second-order estimate and the exception count

| Files | What to inspect |
| --- | --- |
| [Threshold](Threshold.lean), [Near](Near.lean) | `Weird.near_divisor` reduces a potential equality or violation at $T\ge32$ to $T-2<L<T+2$ and $L\mid 2^{k+1}-1+b$ with $0\le b\le5$. |
| [Cube](Cube.lean), [Extremizers](Extremizers.lean), [Equality](Equality.lean) | `Weird.cube_envelope` gives the polynomial bound and necessary equality parameters when $k+1=3m$ and $m\ge5$. `envelope_pair` gives the prime-pair converse for $T\ge8$. `envelope_power` proves the power comparison. `equality_8` and `equality_17` check both examples. |
| [Offsets](Offsets.lean) | `offset_family` proves weirdness, the quotient and the excess from the integer constraints of the construction. The classification of finite limits uses an additional argument on pp. 5–6 of [the paper](../Envelope.pdf#page=5). |
| [Candidates](Candidates.lean), [Spacing](Spacing.lean), [Planes](Planes.lean) | The candidate equation, `Spacing.gap` and the bound on points in one plane. `finite_of_plane_cover` assumes a finite cover when deducing finiteness. |
| [DigitTest](DigitTest.lean), [ShiftedTest](ShiftedTest.lean), [Survivors](Survivors.lean) | The necessary digit inequalities, sign test and both exclusions at $n=17,28$. In `shifted_interval` the signed constant is the paper’s $b-1$, and the digit variable is $E-jQ$. |

The Subspace Theorem, the applications of it in the papers, the quantitative count, the finite limit argument and the [search executions](../checks/README.md) are outside the formalization. The arithmetic scripts have separate records. Human review of the statements and the cited literature remains valuable.
