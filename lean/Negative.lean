import Quotient

/-!
The case M < Lx. This module proves the strict constant-one bound here
using only inequalities between integers. The residue progression and
its last quotient are supplied by the companion proof of the main paper.
-/

namespace Iannucci
variable {M p q a x J t u L c i v : ℤ}

lemma negative_product
    (hj : 1 ≤ J) (hm : 0 < M) (ha : 0 < a) (hx : 0 < x)
    (h1 : J*a < x^2) (h2 : x*a < 2*J*M*p)
    (h3 : p^2 < 3*M^2) (h4 : 12*J < M) : a^3 < M^5 := by
  have jp : 0 < J := by omega
  have prod : J*a^3 < 4*J^2*M^2*p^2 := by
    have h5 := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos ha)
    have h6 := mul_self_lt_mul_self (show 0 ≤ x*a by positivity) h2
    nlinarith only [h5,h6]
  have k := mul_lt_mul_of_pos_left h3 (show 0 < 4*J^2*M^2 by positivity)
  have l := mul_lt_mul_of_pos_right h4 (show 0 < J*M^4 by positivity)
  apply lt_of_mul_lt_mul_left _ jp.le
  nlinarith only [prod,k,l]

lemma Strip.negative_excess (S : Strip M p q a x J t u L c i v)
    (hd : M < L*x) : a^3 < M^5 := by
  have hj := S.size
  have hv := S.lower
  have hl := S.upper
  have hx := S.gap.size
  have hp := S.gap.sum
  have hs := S.gap.small
  have ha := S.gap.positive
  have jp : 0 < J := by omega
  have xp : 0 < x := by omega
  have mp : 0 < M := by omega
  have pp : 0 < p := by omega
  have qp : 0 < q := by linarith [S.gap.larger]
  have hq := S.gap.larger
  have he := S.gap.excess
  have hlow := S.gap.low
  have hhi := S.gap.high
  have ht := S.first
  have hb := S.below
  have i1 : J ≤ J*L := by nlinarith
  have hc : c < 0 := by linarith [S.total]
  have l2 := S.negative_L hc
  have ci : i ≤ -c := by linarith [S.total,S.link]
  have ii : 2*J+1 ≤ i := by nlinarith [S.link]
  have di : i*p < (-u)*x := by
    nlinarith only [mul_le_mul_of_nonneg_right ci pp.le,S.residue,hb]
  have du : J*(-u)+2 ≤ x := by
    have hf := S.final
    rw [mul_neg]
    omega
  have da : a < (-u)*x := by linarith [S.start]
  have ua : J*a < x^2 := by
    nlinarith only [mul_lt_mul_of_pos_left da jp,
      mul_le_mul_of_nonneg_right du xp.le, xp]
  have xq : x*q < M*p := by nlinarith
  have xa : x*a < 2*J*M*p := by
    have ra : a < 2*J*q := by nlinarith
    nlinarith only [mul_lt_mul_of_pos_left ra xp,mul_lt_mul_of_pos_left xq jp]
  have i0 : 0 < i := by omega
  have up : -x < u := (inside hj ht hb S.final S.last).1
  have q2 : 2*M+x < q := by nlinarith [S.line]
  have m2 : M*x+x^2 < M^2 := by
    nlinarith only [mul_lt_mul_of_pos_left q2 xp,xq,congrArg (M*·) hp]
  have p2 : p^2 < 3*M^2 := by
    rw [hp]
    nlinarith only [m2, mul_lt_mul_of_pos_left hs mp]
  have x2 : 2*J*i+2 < x := by
    have k1 := mul_lt_mul_of_pos_left di jp
    have k2 := mul_le_mul_of_nonneg_right du xp.le
    have k3 := mul_lt_mul_of_pos_left (show 2*x < p by omega)
      (show 0 < J*i by positivity)
    apply lt_of_mul_lt_mul_right _ xp.le
    nlinarith only [k1,k2,k3]
  have x8 : 8*J ≤ x := by
    nlinarith only [mul_le_mul_of_nonneg_left ii jp.le,x2,hj,sq_nonneg (J-1)]
  have x3 : 3*x < 2*M := by
    by_contra! h
    nlinarith only [m2, mul_le_mul_of_nonneg_right h mp.le,
      mul_le_mul_of_nonneg_right h xp.le,sq_pos_of_pos xp]
  exact negative_product hj mp ha xp ua xa p2 (by omega)

end Iannucci

#print axioms Iannucci.negative_product
#print axioms Iannucci.Strip.negative_excess
