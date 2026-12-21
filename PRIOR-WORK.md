# Relation to prior work

The notation here is $N=2^kpq$, $M=2^{k+1}-1$, $a=\sigma(N)-2N$, $J=\lfloor a/q\rfloor$, with $k\ge1$ and odd primes $p<q$. This comparison concerns the texts listed below. It is not a claim of priority.

## Iannucci’s conjecture

Douglas E. Iannucci’s [journal article, p. 87](https://www.iosrjournals.org/iosr-jm/papers/Vol11-issue3/Version-3/K0113386130.pdf#page=2) and [arXiv manuscript, p. 3](https://arxiv.org/pdf/1504.02761#page=3) give the lower bound $M<a$, the range $M<p<2M$ and the representation criterion. The conjecture in (6) concerns the smaller **upper** bound $3a<(M+1)(M+2)$.

[Theorem 1.1](Iannucci.pdf#page=1) proves $3a<M(M+3)$. This is the same upper bound for the allowed integers. The two right sides differ by two, $M(M+3)\equiv 2\bmod 4$ and $4\mid a$. There is no further improvement from this change of form.

## Three notes by Yi Yu

Dates below are those printed in the PDFs. Zenodo lists 1 December 2026 as the publication date for all three. The three records and Kawane’s record below were checked against their latest versions on 21 December 2026. The PDFs matched the checksums in those records. Each row gives Theorem 1 in the notation of this repository.

| Text | Bound | Use here |
| --- | --- | --- |
| [Square-root excess bound](https://doi.org/10.5281/zenodo.24701773), 30 November 2026 | $J^2<M$ | Earlier form of the quotient bound. |
| [Abundance bound](https://doi.org/10.5281/zenodo.24706036), 30 November 2026 | $2(J+1)^2<M$ | Equations (1) and (2) already contain the common-step and last-quotient constraints. |
| [Quadratic excess bound](https://doi.org/10.5281/zenodo.24721868), 1 December 2026 | $(J+1)(2J+3)\le M$ | The sign split and step estimates on pp. 2–3 give the ingredients for Lemma 2.1. |

In Yu’s notation $A=M$, $\Delta=a$, the least residue $r_j=p-t_j$, the step $s=u$, and the coefficient $t=L$ in $q=Lp+u$. Both accounts use $x=p-M$ and $D=M-Lx$.

- In the [middle note, p. 2, equation (2)](https://zenodo.org/records/24706036/files/ext_erdosproblems_470_ii_sc_ext1.pdf?download=1), Yu has $LJ\le\lfloor a/p\rfloor\le LJ+L-1$. Since the remainder is positive, $i=\lceil a/p\rceil=\lfloor a/p\rfloor+1$. Thus $1\le v=i-LJ\le L$ is exactly the same constraint.
- The [December 1 proof](https://zenodo.org/records/24721868/files/ext_erdosproblems_470_ii_sc_ext2.pdf?download=1) gives $Jd\le x-2$ for $d=\lvert u\rvert$. For $D<0$ it gives $2J^2p<x^2$ and $x\ge4J^2+4$. For $D\ge0$ see (4)–(6) and the case $t=1$ for $D\ge(L+1)J+1$, $d\ge\max(L+1,J+2)$ and $d\ge2J+2$ when $L=1$. The [source](https://zenodo.org/records/24721868/files/ext_erdosproblems_470_ii_sc_ext2.tex?download=1) is also available.

## What the papers deduce

1. **Iannucci’s upper bound.** In [Section 3](Iannucci.pdf#page=3), a violation forces $(x-2J-2)M<3Jx$. This requires $J\ge1$ and $x<5J+2$. The step estimates above exclude all cases. The Lean proof derives a short list of steps and rules them out separately.
2. **An estimate in terms of $p$.** For $J\ge1$, the same inputs give $a<pM^{2/3}$. For $D<0$ the comparison is $(J+1)^3M<x^3$. For $D\ge0$ the last quotient gives $i\le L(J+1)$ and the proof shows $(L(J+1))^{3/2}<M$. Yu’s stated bound $a<q(\sqrt{8M+1}-1)/4$ can be smaller for some ratios $q/p$. The [example at $k=11$](Iannucci.pdf#page=4) rules out the particular inequality $a<2M^{5/3}$ without the extra hypothesis.
3. **An estimate in terms of $M$.** [The refinement](Refinement.pdf) uses $Lp\le M(L+1)$ in the nonnegative case. If $a^3\ge M^5$, the comparison forces $L=J+1=r$, $M=r(p-M+r)$ and $q=rp+r+1$. The resulting bound $a^3<M^5+aM^3$ holds for every $J\ge1$.
4. **The second term and exceptional exponents.** The [second-order paper](Envelope.pdf) reduces a possible violation to a divisor close to $2^{(k+1)/3}$ of one of six consecutive integers. It uses Schlickewei’s Subspace Theorem as stated in [Evertse, (2.2), p. 5](https://arxiv.org/pdf/1008.2268#page=5). The [gap paper](Gaps.pdf) combines an elementary determinant calculation with [Theorem 2.1, pp. 5–7](https://arxiv.org/pdf/1008.2268#page=7). Its upper bound counts exponents. It gives no upper bound for their locations.

## Scope of the comparison

[Reid Ryo Kawane, version 3, Theorem 4](https://zenodo.org/records/24995153) treats a region near $2^{k+2}$. In the notation here, the offsets in that criterion require $jq+M+1\le a<(j+1)p$. Thus $J=j$ and $\lceil a/p\rceil=J+1$. For $J\ge1$, $i=LJ+v$ with $1\le v\le L$ forces $L=1$. The exceptional parameters in the refinement require $L=J+1\ge2$.

The three Yu texts were checked in full. The ingredients above are substantial overlap. I did not find a statement there of Iannucci’s (6) as proved, the conditional $p$-bound, the refinement or the second-order bound. Further work may contain these deductions in another form. A review should check for revised versions, unpublished arguments and equivalent parameterizations. Neither formal verification nor distinct proofs establish novelty.

The 118-digit example illustrates a ratio close to one. Its size is not a record claim. The [infinitude problem](https://old.renyi.hu/~p_erdos/1974-24.pdf#page=5) remains separate.
