# Questions for reviewers

The [four-page paper](Iannucci.pdf) can be read on its own. A first review can focus on Section 3 and the comparison with Yu.

## Iannucci’s inequality

1. Compare [Iannucci’s equation (6)](https://arxiv.org/pdf/1504.02761#page=3) with [Theorem 1.1](Iannucci.pdf#page=1) and [the Lean statement](lean/ReadBack.lean#L11). Here $\sigma$ sums **all** positive divisors. Weirdness concerns distinct **proper** divisors. No condition on $a/q$ is needed in Theorem 1.1.
2. Check equation (10) on [page 3](Iannucci.pdf#page=3). Does a hypothetical violation force $J\ge1$ and $x<5J+2$? Check the cases $D<0$, then $D\ge0$ with $L\ge2$ or $L=1$.
3. Compare equations (6)–(9) with the [notation and references](PRIOR-WORK.md). Has either deduction in Section 3 appeared elsewhere? In particular, Yu’s earlier equation (2) already gives the last-quotient constraint.
4. Check the conditional estimate for $a\ge q$ at the split $L=J+1$. For $a<q$, [Example 4.1](Iannucci.pdf#page=4) violates even $a^3<8M^5$. The [subset check](checks/check_subsets.py) verifies it without the progression. The [certificate checker](checks/verify_example.py) covers Example 4.2.

## Companion papers

- [Refinement, pp. 2–3](Refinement.pdf#page=2). Check the estimates for $D<0$ and the three cases for $L+1$ against $J+1$. Do the exceptional parameters follow with the strict endpoints stated?
- [Second-order estimate, pp. 3–4](Envelope.pdf#page=3). Check the localization lemma, the parity of $h$ and the excluded factorizations. Separate the threshold $T\ge32$ in the necessity proof from $T\ge8$ in the converse.
- [Second-order estimate, pp. 4–6](Envelope.pdf#page=4). Check the cancellation in (9), the product $O(X^{4\theta-1})$ and the second application of the Subspace Theorem when $w=0$. In Theorem 4, verify the step selection and the parity behind the limit. No existence of an infinite prime family is asserted.
- [Exceptional exponents, pp. 2–3](Gaps.pdf#page=2). Check the determinant, the divisibility of $e+1$ if it vanishes and the hypotheses for Evertse’s quantitative theorem. The count bounds how many indices may occur, without bounding the largest index.
- [Finite checks](checks/README.md). Check both ends of the ranges, the extraction of digits, integer widths, the four offsets and six shifts, and the two exclusions. A fresh run on another machine would be useful.

A useful report identifies the paper and equation or the Lean declaration. For a failed check, include the operating system, tool versions, command and first error. For potential overlap, please include the relevant theorem or page.
