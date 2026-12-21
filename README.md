# Iannucci’s conjecture on the excess of weird numbers

[Akshat Bhaskar](https://orcid.org/0009-0005-8948-9205) · 21 December 2026 · Preprint for review

[![DOI: 10.5281/zenodo.25501048](https://zenodo.org/badge/DOI/10.5281/zenodo.25501048.svg)](https://doi.org/10.5281/zenodo.25501048) [BibTeX](Iannucci.bib) · [ORCID 0009-0005-8948-9205](https://orcid.org/0009-0005-8948-9205)

**[Read the four-page paper](Iannucci.pdf)** · [LaTeX](Iannucci.tex) · [Lean statement](lean/ReadBack.lean#L11) · [Relation to prior work](PRIOR-WORK.md)

A positive integer is *weird* if its proper divisors sum to more than the integer, but no subset of them sums to it. Let $N=2^kpq$ be weird, where $k\ge 1$ and $p<q$ are odd primes. Write $M=2^{k+1}-1$ and let $a=\sigma(N)-2N$ be the excess.

The paper proves [Iannucci’s conjecture (6), p. 87](https://www.iosrjournals.org/iosr-jm/papers/Vol11-issue3/Version-3/K0113386130.pdf#page=2) for every such $N$.

$$ M < a < \frac{(M+1)(M+2)}{3}. $$

**If $a\ge q$**, the same argument gives

$$ a < pM^{2/3} < 2M^{5/3}. $$

At $k=11$, $p=4099$ and $q=3368353$, the excess is $3316088<q$ and exceeds $2M^{5/3}$. This explains the hypothesis in the second result. [Example 4.2](Iannucci.pdf#page=4) gives a [118-digit weird number](checks/example.txt) with $0.999999999<a/M^{5/3}<1$. Its [prime certificates](checks/primes.json) and [integer checker](checks/verify_example.py) are included.

The proof uses the residue progression and intermediate estimates in Yi Yu’s [quotient argument](https://doi.org/10.5281/zenodo.24706036) and [quadratic bound](https://doi.org/10.5281/zenodo.24721868). Section 3 gives the deductions for the excess. Independent review and priority checks remain open.

## Further results

The following papers all assume $a\ge q$.

| Paper | Result | Verification |
| --- | --- | --- |
| [A sharper bound](Refinement.pdf) · [TeX](Refinement.tex) | $a^3<M^5+aM^3$ for all $k$. At most one prime pair per exponent can have $a^3\ge M^5$. | [Lean theorem](lean/Refinement.lean) and [converse construction](lean/Parameters.lean) |
| [A second-order bound](Envelope.pdf) · [TeX](Envelope.tex) | A polynomial bound with equality at $k=8,17$. Theorem 4 describes possible finite limits of the normalized deficit. | [Integral case](lean/Cube.lean), [converse](lean/Extremizers.lean) and [examples](lean/Equality.lean) in Lean. The asymptotic and limit arguments are written proofs. |
| [Exceptional exponents](Gaps.pdf) · [TeX](Gaps.tex) | A spacing inequality and a bound of $10^{20}$ on the number of candidate exponents for $a^3\ge M^5$. | [Spacing](lean/Spacing.lean) and [plane argument](lean/Planes.lean) in Lean. The quantitative Subspace Theorem is used in the paper. |

For $T=2^{(k+1)/3}$ the second-order estimate is

$$ a \le T^5-T^4-4T^3+2T^2-2T-4 < M^{5/3}-M^{4/3}. $$

The paper proves this for $3\mid k+1$ with $T\ge32$, and for all sufficiently large $k$. A separate [finite calculation](checks/README.md) together with the integral case covers $1\le k\le 10^8$. The asymptotic proof gives no explicit cutoff. The statement for every $k$ remains open here.

## Reproduce the checks

From this folder, run these commands with Python 3.10 or newer. They use only the standard library.

~~~sh
python checks/verify_example.py
python checks/verify_release.py
~~~

The first command prints the full example and verifies 51 primes, counting 2. The second checks the distribution, the recorded Lean results and the short arithmetic tests. [Full computation instructions](checks/README.md) include the two implementations used for each large search.

For a new proof check, install Git and [elan](https://lean-lang.org/install/), then run

~~~sh
cd lean
python verify.py
~~~

The [proof guide](lean/README.md) lists the dependencies and theorem names. The [verification record](lean/verification.txt) covers 25 modules, 130 named axiom reports including supporting lemmas, and 25 module replays. The finite searches run outside Lean.

### Typeset the papers

Each source includes its bibliography. Run `tectonic Iannucci.tex` from the repository root, then repeat for the other three sources. The PDFs were rebuilt byte for byte with Tectonic `0.17.0+20260731`, the same cached TeX resources and `SOURCE_DATE_EPOCH=1797811200`. For example, in a compatible shell with the cache populated, run

~~~sh
SOURCE_DATE_EPOCH=1797811200 tectonic --only-cached Iannucci.tex
~~~

The PDF links to local files expect the folder structure of the extracted ZIP. Some viewers restrict these links. The same files are accessible through the links above.

## Review

The [review checklist](REVIEW.md) suggests specific points to examine. References to earlier proofs, corrections and independent reproductions are welcome. These bounds leave the [infinitude of primitive weird numbers](https://lefttosolve.com/p/Erdos470.erdos_470.parts.ii) open.

## Cite the preprint

[Akshat Bhaskar](https://orcid.org/0009-0005-8948-9205) (2026). *Iannucci's conjecture on the excess of weird numbers*. Zenodo, v1.0.0-rc.4. [doi:10.5281/zenodo.25501048](https://doi.org/10.5281/zenodo.25501048)

```bibtex
@misc{bhaskar2026iannucci,
  author    = {Bhaskar, Akshat},
  title     = {Iannucci's conjecture on the excess of weird numbers},
  year      = {2026},
  month     = dec,
  publisher = {Zenodo},
  note      = {Preprint, version v1.0.0-rc.4},
  doi       = {10.5281/zenodo.25501048},
  url       = {https://doi.org/10.5281/zenodo.25501048}
}
```

[Citation information](CITATION.cff) · [File hashes](SHA256SUMS)
