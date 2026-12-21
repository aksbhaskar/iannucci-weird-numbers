import DigitTest

/-! Signed fractional digits for the shifted divisibility test. -/

namespace Iannucci

/-- Here r is the proposed divisor, d lies between -2 and 2 and
(r+d)^3+b = r*t. The integer b ranges from -1 to 4. E approximates Q*d,
so it includes the signed offset. -/
theorem shifted_interval {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {r d t g Q E F b : K}
    (hd : -2 ≤ d) (hd' : d ≤ 2) (hb : -1 ≤ b) (hb' : b ≤ 4)
    (hQ : 0 < Q) (hr : Q ≤ r) (ht : (r+d)^3+b = r*t)
    (hE : -2*Q ≤ E) (hE1 : E ≤ Q*d) (hE2 : Q*d < E+1)
    (hF1 : F ≤ Q*((r+d)^2-g)) (hF2 : Q*((r+d)^2-g) < F+1) :
    -40*Q ≤ Q^2*(2*t-3*g+r^2)-3*(F*Q+E^2) ∧
    Q^2*(2*t-3*g+r^2)-3*(F*Q+E^2) ≤ 40*Q := by
  have rp := lt_of_lt_of_le hQ hr
  let f := Q*((r+d)^2-g)-F
  let y := Q*d-E
  let z := Q*d+E
  let D := 3*Q*f+3*y*z
  let A := Q^2*(2*t-3*g+r^2)-3*(F*Q+E^2)
  have hf : 0 ≤ f := sub_nonneg.mpr hF1
  have hf' : f ≤ 1 := by unfold f; linarith only [hF2]
  have hy : 0 ≤ y := sub_nonneg.mpr hE1
  have hy' : y ≤ 1 := by unfold y; linarith only [hE2]
  have hz : -4*Q ≤ z := by unfold z; linarith only [hE,hE1]
  have hz' : z ≤ 4*Q := by
    unfold z
    nlinarith only [hE1,mul_le_mul_of_nonneg_left hd' hQ.le]
  have hD : -12*Q ≤ D := by
    unfold D
    nlinarith only [mul_le_mul_of_nonneg_left hz hy,
      mul_le_mul_of_nonneg_left hy' hQ.le,mul_nonneg hQ.le hf]
  have hD' : D ≤ 15*Q := by
    unfold D
    nlinarith only [mul_le_mul_of_nonneg_left hf' hQ.le,
      mul_le_mul_of_nonneg_left hz' hy,mul_le_mul_of_nonneg_left hy' hQ.le]
  have hid : r*A = r*D + 2*Q^2*(d^3+b) := by
    unfold A D y z f
    linear_combination -2*Q^2*ht
  have dl : -9 ≤ d^3+b := by
    have hh := mul_nonneg (show 0 ≤ d+2 by linarith only [hd])
      (show 0 ≤ d^2-2*d+4 by nlinarith only [sq_nonneg (d-1)])
    nlinarith only [hh,hb]
  have dh : d^3+b ≤ 12 := by
    have hh := mul_nonneg (show 0 ≤ 2-d by linarith only [hd'])
      (show 0 ≤ d^2+2*d+4 by nlinarith only [sq_nonneg (d+1)])
    nlinarith only [hh,hb']
  have rq := mul_le_mul_of_nonneg_right hr hQ.le
  change -40*Q ≤ A ∧ A ≤ 40*Q
  constructor
  · apply le_of_mul_le_mul_left _ rp
    nlinarith only [hid,rq,mul_le_mul_of_nonneg_left hD rp.le,sq_nonneg Q,
      mul_le_mul_of_nonneg_left dl (sq_nonneg Q)]
  · apply le_of_mul_le_mul_left _ rp
    nlinarith only [hid,rq,mul_le_mul_of_nonneg_left hD' rp.le,sq_nonneg Q,
      mul_le_mul_of_nonneg_left dh (sq_nonneg Q)]

/-- The implementation compares the high word of U, reduced modulo Q. -/
theorem shifted_residue {Q U L : ℤ} (hq : 0 < Q)
    (lo : -40*Q ≤ Q^2*L-U) (hi : Q^2*L-U ≤ 40*Q) :
    (U/Q)%Q ≤ 40 ∨ Q-40 ≤ (U/Q)%Q := by
  have h := Int.emod_add_mul_ediv (U/Q) Q
  have ha : U/Q ≤ Q*L+40 := by
    have hh : U/Q < Q*L+40+1 := by
      apply (Int.ediv_lt_iff_lt_mul hq).mpr
      nlinarith only [lo,hq]
    omega
  have hb : Q*L-40 ≤ U/Q := by
    apply (Int.le_ediv_iff_mul_le hq).mpr
    nlinarith only [hi]
  rcases le_or_gt L (U/Q/Q) with h1 | h1
  · left
    nlinarith only [h,ha,mul_le_mul_of_nonneg_left h1 hq.le]
  · right
    have h2 : U/Q/Q+1 ≤ L := by omega
    nlinarith only [h,hb,mul_le_mul_of_nonneg_left h2 hq.le]

end Iannucci

#print axioms Iannucci.shifted_interval
#print axioms Iannucci.shifted_residue
