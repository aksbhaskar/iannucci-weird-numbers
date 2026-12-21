import Candidates

/-!
The exclusion test for blocks of binary digits, independent of the way the
digits are computed. No real-valued floating point operation is needed.
-/

namespace Iannucci

/-- The two digit blocks enclose the fractional parts of the cube root
and its square. Here r is the integer part of the first root, e is the
fractional part, g is the integer part of its square and t is M / r. -/
theorem digit_interval {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {r e t g Q E F : K}
    (he : 0 ≤ e) (he' : e < 1) (hQ : 0 < Q) (hr : Q ≤ r)
    (ht : (r+e)^3 = r*t+1)
    (hE : 0 ≤ E) (hE1 : E ≤ Q*e) (hE2 : Q*e < E+1)
    (hF1 : F ≤ Q*((r+e)^2-g)) (hF2 : Q*((r+e)^2-g) < F+1) :
    -2*Q ≤ Q^2*(2*t-3*g+r^2)-3*(F*Q+E^2) ∧
    Q^2*(2*t-3*g+r^2)-3*(F*Q+E^2) ≤ 9*Q := by
  have rp := lt_of_lt_of_le hQ hr
  let f := Q*((r+e)^2-g)-F
  let b := Q*e-E
  let c := Q*e+E
  let D := 3*Q*f+3*b*c
  let A := Q^2*(2*t-3*g+r^2)-3*(F*Q+E^2)
  have hf : 0 ≤ f := sub_nonneg.mpr hF1
  have hf' : f ≤ 1 := by unfold f; linarith only [hF2]
  have hb : 0 ≤ b := sub_nonneg.mpr hE1
  have hb' : b ≤ 1 := by unfold b; linarith only [hE2]
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c ≤ 2*Q := by
    unfold c
    nlinarith only [hE1,mul_lt_mul_of_pos_left he' hQ]
  have hD : 0 ≤ D := by unfold D; positivity
  have hD' : D ≤ 9*Q := by
    unfold D
    nlinarith only [mul_le_mul_of_nonneg_left hf' hQ.le,
      mul_le_mul_of_nonneg_right hb' hc,hc']
  have hid : r*A = r*D + 2*Q^2*(e^3-1) := by
    unfold A D b c f
    linear_combination -2*Q^2*ht
  change -2*Q ≤ A ∧ A ≤ 9*Q
  constructor
  · apply le_of_mul_le_mul_left _ rp
    nlinarith only [hid,mul_le_mul_of_nonneg_left hr hQ.le,
      mul_nonneg rp.le hD,show 0 ≤ Q^2*e^3 by positivity]
  · apply le_of_mul_le_mul_left _ rp
    have eh : e^3 ≤ 1 := by simpa using pow_le_pow_left₀ he he'.le 3
    nlinarith only [hid,mul_le_mul_of_nonneg_left hD' rp.le,
      mul_le_mul_of_nonneg_left eh (sq_nonneg Q)]

/-- Pass from the signed interval to a residue modulo Q². -/
theorem digit_residue {Q U L : ℤ}
    (lo : -2*Q ≤ Q^2*L-U) (hi : Q^2*L-U ≤ 9*Q) :
    U % (Q^2) ≤ 2*Q ∨ Q^2-9*Q ≤ U % (Q^2) := by
  have h := Int.emod_add_mul_ediv U (Q^2)
  rcases le_or_gt L (U/(Q^2)) with h1 | h1
  · left
    nlinarith only [h,lo,mul_le_mul_of_nonneg_left h1 (sq_nonneg Q)]
  · right
    have h2 : U/(Q^2)+1 ≤ L := by omega
    nlinarith only [h,hi,mul_le_mul_of_nonneg_left h2 (sq_nonneg Q)]

end Iannucci

#print axioms Iannucci.digit_interval
#print axioms Iannucci.digit_residue
