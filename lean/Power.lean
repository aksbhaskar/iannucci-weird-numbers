import Weird

/-! An ordered-ring form of the final cube-root comparison. -/

namespace Iannucci

/-- With u the positive cube root of M, the polynomial inequality
implies a < M^(5/3) + M^(4/3)/3, after clearing the factor 3. -/
lemma power_comparison {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {u A : K} (hu : 1 ≤ u) (ha : 0 < A)
    (h : A^3 < (u^3)^5+A*(u^3)^3) : 3*A < 3*u^5+u^4 := by
  have up : 0 < u := lt_of_lt_of_le zero_lt_one hu
  let B := 3*u^5+u^4
  have bp : 0 < B := by unfold B; positivity
  have h1 : B^2 ≥ 9*u^9 := by
    unfold B
    have h2 := mul_nonneg (show 0 ≤ u-1 by linarith) (show 0 ≤ u^9 by positivity)
    nlinarith only [h2,show 0 ≤ u^8 by positivity,show 0 ≤ u^9 by positivity]
  have h2 : B^3 = 27*u^15+9*B*u^9+u^12 := by unfold B; ring
  by_contra! he
  have h3 : 0 ≤ 3*A-B := sub_nonneg.mpr he
  have h4 : 0 ≤ (3*A)^2+3*A*B+B^2-9*u^9 := by
    linarith only [h1,sq_nonneg (3*A),show 0 < 3*A*B by positivity]
  nlinarith only [mul_nonneg h3 h4,h,h2,show 0 < u^12 by positivity]

end Iannucci

#print axioms Iannucci.power_comparison
