import Refinement

/-!
Ordered-ring estimates at the second-order threshold. T is the positive
cube root of M+1, which may lie outside the integers.
-/

namespace Iannucci

def envelope {K : Type*} [CommRing K] (T : K) : K :=
  T^5-T^4-4*T^3+2*T^2-2*T-4

namespace SecondOrder

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {T M a b r L : K}

lemma threshold (ht : 32 ≤ T) (hm : M = T^3-1) (ha : envelope T ≤ a) :
    M*(T^2-T-4) < a ∧ 0 < T^2-T-4 ∧ 8*M < (T^2-T-4)^2 ∧
    (T-3)*M < (T^2-T-4)^2 := by
  subst M
  unfold envelope at ha
  have hp : 0 < T := by linarith
  have h1 : 32*T ≤ T^2 := by nlinarith only [mul_le_mul_of_nonneg_right ht hp.le]
  have h2 : 32*T^2 ≤ T^3 := by nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg T)]
  have h3 : 32*T^3 ≤ T^4 := by
    nlinarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ T^3 by positivity)]
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [ha,ht,h1,h2,h3]

lemma coarse (ht : 32 ≤ T) (hm : M = T^3-1) (mp : 0 < M)
    (hl : 1 ≤ L) (hr : 2 ≤ r) (hw : T^2-T-4 < (L+1)*r)
    (hlow : L*r^2 ≤ M) (hupp : (r-1)*(L+1)^2 ≤ M) :
    T-6 < L ∧ L < T+2 ∧ T-4 < r ∧ T^3 < 2*L*(L+1)*(r-1) := by
  have lp : 0 < L := by linarith only [hl]
  have rp : 0 < r := by linarith only [hr]
  have tp : 0 < T := by linarith only [ht]
  have h1 : 32*T ≤ T^2 := by nlinarith only [mul_le_mul_of_nonneg_right ht tp.le]
  obtain ⟨_,kp,km,km'⟩ := threshold ht hm (le_refl (envelope T))
  have lo : T-6 < L := by
    have k1 := mul_lt_mul_of_pos_left
      (show (T^2-T-4)^2 < ((L+1)*r)^2 by gcongr) lp
    have k2 := mul_le_mul_of_nonneg_left hlow (sq_nonneg (L+1))
    have k3 := mul_le_mul_of_nonneg_right (show (L+1)^2 ≤ L*(L+3) by nlinarith only [hl]) mp.le
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ L*M by positivity)
    nlinarith only [k1,k2,k3,mul_lt_mul_of_pos_left km' lp]
  have ub : (L+1)^2 ≤ M := by
    nlinarith only [hupp,mul_le_mul_of_nonneg_right hr (sq_nonneg (L+1))]
  have hi : L < T+2 := by
    have half : 2*(L+1) < T^2-T-4 := by
      by_contra! e
      have k := mul_self_le_mul_self kp.le e
      nlinarith only [ub,k,km,mp]
    by_contra! he
    have u1 : (T+3)*(T^2-T-4-(T+3)) ≤ (L+1)*(T^2-T-4-(L+1)) := by
      nlinarith only [mul_nonneg (show 0 ≤ L+1-(T+3) by linarith only [he])
        (show 0 ≤ T^2-T-4-(L+1)-(T+3) by linarith only [he,half])]
    have u2 := mul_lt_mul_of_pos_left hw (show 0 < L+1 by positivity)
    nlinarith only [hupp,u1,u2,ht,h1,hm]
  have rr : T-4 < r := by
    by_contra! e
    have k1 := mul_lt_mul_of_pos_right (show L+1 < T+3 by linarith only [hi]) rp
    have k2 := mul_le_mul_of_nonneg_left e (show 0 ≤ T+3 by positivity)
    nlinarith only [hw,k1,k2]
  have prod : T^3 < 2*L*(L+1)*(r-1) := by
    have h2 : 4*T < 5*L := by linarith only [lo,ht]
    have h3 : 4*T < 5*(L+1) := by linarith only [lo,ht]
    have h4 : 4*T < 5*(r-1) := by linarith only [rr,ht]
    have h5 := mul_lt_mul_of_pos_right h2 (show 0 < 4*T by positivity)
    have h6 := mul_lt_mul_of_pos_left h3 (show 0 < 5*L by positivity)
    have h7 := mul_lt_mul_of_pos_right (lt_trans h5 h6) (show 0 < 4*T by positivity)
    have h8 := mul_lt_mul_of_pos_left h4 (show 0 < 5*L*(5*(L+1)) by positivity)
    nlinarith only [h7,h8,show 0 < T^3 by positivity]
  exact ⟨lo,hi,rr,prod⟩

lemma close (ht : 32 ≤ T) (hl : 1 ≤ L)
    (h : r ≤ L) (hw : T^2-T-4 < (L+1)*r) : T-2 < L := by
  by_contra! he
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ L+1 by linarith only [hl])
  have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ L+1 by linarith only [hl])
  have h3 := mul_le_mul_of_nonneg_right he (show 0 ≤ T-2 by linarith only [ht])
  nlinarith only [hw,ht,h1,h2,h3]

end SecondOrder
end Iannucci

#print axioms Iannucci.SecondOrder.threshold
#print axioms Iannucci.SecondOrder.coarse
#print axioms Iannucci.SecondOrder.close
