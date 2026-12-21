import Near

/-! The two survivors of the shifted-divisor search and the sign test
used for very small exponents. The enumeration itself is external. -/

namespace Iannucci
namespace SecondOrder

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {M p q a x J t u L c i v : ℤ} {T : K}

/-- Comparing the polynomial envelope with an integer can be done by a
single calculation over the integers, even at a nonintegral root. -/
lemma sign_test {A Y : K} (ht : 1 ≤ T) (hy : Y = T^3) (ha : 0 ≤ A) :
    let P := Y+2
    let H := A+4*(Y+1)
    A ≤ envelope T ↔ 0 ≤ P^3*(Y^2-Y)-H^3-3*P^2*Y*H := by
  let P := Y+2
  let H := A+4*(Y+1)
  have tp : 0 < T := by linarith
  have yp : 0 < Y := by rw [hy]; positivity
  have pp : 0 < P := by unfold P; positivity
  have hp : 0 < H := by unfold H; positivity
  let f := H^2+P^2*(T^2+T^3+T^4)+H*P*(T^2-T)
  have hh : 0 ≤ T^2-T := by nlinarith only [ht,sq_nonneg (T-1)]
  have fp : 0 < f := by unfold f; positivity
  have he : P^3*(Y^2-Y)-H^3-3*P^2*Y*H = (envelope T-A)*f := by
    unfold f H P envelope
    rw [hy]
    ring
  change A ≤ envelope T ↔ 0 ≤ P^3*(Y^2-Y)-H^3-3*P^2*Y*H
  rw [he]
  constructor
  · exact fun h => mul_nonneg (sub_nonneg.mpr h) fp.le
  · intro h
    by_contra! hn
    exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos (sub_neg.mpr hn) fp)

theorem exclude_17 (N : Near T J L c v) (ht : 0 ≤ T)
    (hm : T^3 = 2^17) (hl : L = 49) (hb : L-v+1-c = 4) : False := by
  have h1 : 50 < T := by
    apply (pow_lt_pow_iff_left₀ (by norm_num : (0:K) ≤ 50) ht
      (show 3 ≠ (0:ℕ) by decide)).mp
    rw [hm]
    norm_num
  have h2 : J+1 ≤ 45 := by have := N.middle; omega
  have h3 : (J:K)+1 ≤ 45 := by exact_mod_cast h2
  have hw := N.product
  rw [hl] at hw
  norm_num at hw
  nlinarith only [h1,h3,hw,sq_nonneg (T-50)]

theorem exclude_28 (S : Strip M p q a x J t u L c i v)
    (N : Near T J L c v) (ht : 0 ≤ T) (hm : T^3 = 2^28)
    (hM : M = 2^28-1) (hl : L = 645) (hb : L-v+1-c = 0) : False := by
  have h1 : 10321 < 16*T := by
    apply (pow_lt_pow_iff_left₀ (by norm_num : (0:K) ≤ 10321)
      (show 0 ≤ 16*T by positivity) (show 3 ≠ (0:ℕ) by decide)).mp
    rw [mul_pow,hm]
    norm_num
  have hw := N.product
  rw [hl] at hw
  norm_num at hw
  have h2 : 644 ≤ J+1 := by
    by_contra! he
    have he' : (J:K)+1 ≤ 643 := by exact_mod_cast (show J+1 ≤ 643 by omega)
    nlinarith only [hw,he',h1,sq_nonneg (16*T-10321)]
  have h3 : x+(J+1) = 416179 := by
    have ht0 := S.total
    rw [hM,hl] at ht0
    rw [hl] at hb
    linarith only [ht0,hb]
  have hh := S.gap.even
  have hh1 := N.middle
  have hx : x = 415534 := by omega
  have hj : J = 644 := by omega
  have hd : L*x ≤ M := by rw [hl,hx,hM]; decide
  have h4 := (S.nonnegative_bounds hd).2.2.2.1
  rw [hj,hx] at h4
  norm_num at h4

end SecondOrder
end Iannucci

#print axioms Iannucci.SecondOrder.sign_test
#print axioms Iannucci.SecondOrder.exclude_17
#print axioms Iannucci.SecondOrder.exclude_28
