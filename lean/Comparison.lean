import Weird

/-! Integer estimates for the two cases b ≤ r and b ≥ r+2.
The missing integer b = r+1 is treated separately. -/

namespace Iannucci

variable {M a b r : ℤ}

lemma small_parameter (hb : 2 ≤ b) (hr : b ≤ r)
    (h : (b-1)*r^2+b*r ≤ M) : (b*r)^3 ≤ M^2 := by
  have bp : 0 < b := by omega
  have rp : 0 < r := by omega
  have h1 : b*r*(b+r) ≤ 2*M := by
    have e := mul_nonneg (show 0 ≤ b-2 by omega) (show 0 ≤ r-b by omega)
    nlinarith only [h, mul_nonneg rp.le e]
  have h2 := mul_self_le_mul_self (show 0 ≤ b*r*(b+r) by positivity) h1
  nlinarith only [h2,mul_nonneg (sq_nonneg (b*r)) (sq_nonneg (b-r))]

lemma large_parameter (hr : 2 ≤ r) (hb : r+2 ≤ b)
    (h : (r-1)*b^2+2*b-1 ≤ M) : (b*r)^3 ≤ M^2 := by
  have bp : 0 < b := by omega
  have rp : 0 < r := by omega
  have h1 : b*r*(b+r)-2 ≤ 2*M := by
    have e := mul_nonneg (show 0 ≤ r-2 by omega) (show 0 ≤ b-r-2 by omega)
    nlinarith only [h, mul_nonneg bp.le e]
  have h2 : b+r ≤ b*r := by nlinarith
  have h3 : 0 ≤ b*r*(b+r)-2 := by nlinarith
  have h4 : 4 ≤ (b-r)^2 := by nlinarith
  have br : 0 ≤ b*r := by positivity
  have h5 : 4*(b+r) ≤ b*r*(b-r)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left h4 br,h2]
  have h6 := mul_self_le_mul_self h3 h1
  nlinarith only [h6, mul_le_mul_of_nonneg_left h5 br]

lemma diagonal_large (hr : 2 ≤ r) (h : r^3+2*r^2 ≤ M) :
    ((r+1)*r)^3 ≤ M^2 := by
  have rp : 0 < r := by omega
  have h1 := mul_self_le_mul_self (show 0 ≤ r^3+2*r^2 by positivity) h
  have h2 : 0 ≤ r^2+r-1 := by nlinarith
  nlinarith only [h1,mul_nonneg (show 0 ≤ r^3 by positivity) h2]

lemma diagonal_polynomial (hr : 2 ≤ r) (h : r^3+r^2+r ≤ M)
    (ha : 0 < a) (hua : a < M*((r+1)*r)) : a^3 < M^5+a*M^3 := by
  let w := (r+1)*r
  have rp : 0 < r := by omega
  have mp : 0 < M := lt_of_lt_of_le (by positivity) h
  have wp : 0 < w := by unfold w; positivity
  have hM : r*w+r ≤ M := by unfold w; linarith
  have low := mul_self_le_mul_self (show 0 ≤ r*w+r by positivity) hM
  have wn : w^3 < M^2+M*w := by
    have id : w^3 = (r^2+r)*w^2 := by unfold w; ring
    nlinarith only [low,mul_le_mul_of_nonneg_right hM wp.le,id,
      mul_pos (sq_pos_of_pos rp) wp, sq_pos_of_pos rp,mul_pos rp wp]
  have ha2 := mul_self_lt_mul_self ha.le (show a < M*w from hua)
  have h3 := mul_lt_mul_of_pos_right ha2 ha
  have hm : a*(w^2-M) < M^3 := by
    by_cases hsign : w^2-M ≤ 0
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ha.le hsign) (by positivity)
    · have h4 := mul_lt_mul_of_pos_right (show a < M*w from hua) (lt_of_not_ge hsign)
      nlinarith only [h4, mul_lt_mul_of_pos_left wn mp]
  nlinarith only [h3, mul_lt_mul_of_pos_left hm (sq_pos_of_pos mp)]

lemma excess_from_product (ha : 0 < a) (hm : 0 < M)
    (hu : a < M*(b*r)) (h : (b*r)^3 ≤ M^2) : a^3 < M^5 := by
  have e : a^3 < (M*(b*r))^3 := by gcongr
  rw [mul_pow] at e
  nlinarith only [e,mul_le_mul_of_nonneg_left h (show 0 ≤ M^3 by positivity)]

end Iannucci

#print axioms Iannucci.small_parameter
#print axioms Iannucci.large_parameter
#print axioms Iannucci.diagonal_large
#print axioms Iannucci.diagonal_polynomial
#print axioms Iannucci.excess_from_product
