import Negative
import Steps
import Comparison
import Power

/-!
The power bound for a positive quotient. No fractional powers are
needed. For u = M^(1/3), Y = u^2+u/3 has Y^3 = M^2+M*Y+M/27.
Thus a^3 < M^5 + a*M^3 implies a/M < Y.
-/

namespace Iannucci
variable {M p q a x J t u L c i v r : ℤ}

/-- The narrow range of parameters necessary for failure of a^3 < M^5.
These are necessary conditions only. -/
def Exceptional (M p q r : ℤ) : Prop :=
  2 ≤ r ∧ r^3+r^2+r ≤ M ∧ M^2 < ((r+1)*r)^3 ∧
  M = r*(p-M+r) ∧ q = r*p+(r+1)

lemma Exceptional.no_cube (h : Exceptional M p q r)
    {s : ℤ} (hs : 0 ≤ s) : M+1 ≠ s^3 := by
  obtain ⟨hr,low,high,_,_⟩ := h
  have rp : 0 < r := by omega
  have mp : 0 < M := lt_of_lt_of_le (by positivity) low
  have h1 : M < r*(r+1)^2 := by
    by_contra! e
    have h2 := mul_self_le_mul_self (show 0 ≤ r*(r+1)^2 by positivity) e
    nlinarith only [h2,high,show 0 < r^2*(r+1)^3 by positivity]
  have h2 : M+1 < (r+1)^3 := by nlinarith
  have h3 : r^3 < M+1 := by nlinarith
  intro he
  rcases le_or_gt s r with k | k
  · have : s^3 ≤ r^3 := by gcongr
    omega
  · have h4 : r+1 ≤ s := by omega
    have : (r+1)^3 ≤ s^3 := by gcongr
    omega

lemma Strip.refinement (S : Strip M p q a x J t u L c i v) :
    a^3 < M^5 ∨ (Exceptional M p q (J+1) ∧ a^3 < M^5+a*M^3) := by
  have hv := S.lower
  have hl := S.upper
  have hj := S.size
  have ha := S.gap.positive
  have hp := S.gap.sum
  have bm := S.gap.base
  have hm : 0 < M := by omega
  rcases lt_or_ge M (L*x) with hd | hd
  · exact Or.inl (S.negative_excess hd)
  obtain ⟨hu,hD,hx1,hx2,hex⟩ := S.nonnegative_bounds hd
  have hbr : ((L+1)*(J+1))^3 ≤ M^2 → a^3 < M^5 := excess_from_product ha hm hu
  have lp : 0 ≤ L := by omega
  rcases lt_trichotomy L (J+1) with h | h | h
  · left
    apply hbr
    apply small_parameter (by omega) (by omega)
    nlinarith only [hD,mul_le_mul_of_nonneg_left hx2 lp]
  · subst L
    by_cases he : ((J+1+1)*(J+1))^3 ≤ M^2
    · exact Or.inl (hbr he)
    have hsmall : x < J*(J+3)+2 := by
      by_contra! H
      apply he
      apply diagonal_large (by omega)
      nlinarith only [hD,mul_le_mul_of_nonneg_left H lp]
    have low : (J+1)^3+(J+1)^2+(J+1) ≤ M := by
      nlinarith only [hD,mul_le_mul_of_nonneg_left hx2 lp]
    obtain ⟨q1,m1⟩ := hex rfl hsmall
    have px : p-M = x := by linarith
    right
    exact ⟨⟨by omega,low,lt_of_not_ge he,by rw [px]; exact m1,q1⟩,
      diagonal_polynomial (by omega) low ha hu⟩
  · left
    apply hbr
    apply large_parameter (by omega) (by omega)
    nlinarith only [hD,mul_le_mul_of_nonneg_left hx1 lp]

lemma Gap.refinement (G : Gap M p q a x J) (h : q ≤ a) :
    a^3 < M^5+a*M^3 ∧ (a^3 < M^5 ∨ Exceptional M p q (J+1)) := by
  have hj : 1 ≤ J := by
    have h0 := G.jrange.1
    by_contra! e
    have g := G.high
    rw [show J = 0 by omega] at g
    linarith
  obtain ⟨t,u,L,c,i,v,S⟩ := G.strip hj
  rcases S.refinement with low | ⟨hex,high⟩
  · have hm := G.base
    have mp : 0 < M := by omega
    have ap := G.positive
    exact ⟨lt_add_of_lt_of_pos low (by positivity), Or.inl low⟩
  · exact ⟨high,Or.inr hex⟩

theorem Weird.refinement {k p q : ℕ} (hw : Weird (2^k*p*q))
    (hk : 1 ≤ k) (hp : Nat.Prime p) (hq : Nat.Prime q) (hp' : 2 < p) (h : p < q)
    (ha : q ≤ excess (2^k*p*q)) :
    let M : ℤ := 2^(k+1)-1
    let a : ℤ := excess (2^k*p*q)
    a^3 < M^5+a*M^3 ∧ (a^3 < M^5 ∨ Exceptional M p q (a/q+1)) :=
  (hw.lift hk hp hq hp' h).2.refinement (by exact_mod_cast ha)

theorem Weird.cube_index {k p q : ℕ} (hw : Weird (2^k*p*q))
    (hk : 1 ≤ k) (hp : Nat.Prime p) (hq : Nat.Prime q) (hp' : 2 < p) (h : p < q)
    (ha : q ≤ excess (2^k*p*q)) (h3 : 3 ∣ k+1) :
    let M : ℤ := 2^(k+1)-1
    let a : ℤ := excess (2^k*p*q)
    a^3 < M^5 := by
  rcases (hw.refinement hk hp hq hp' h ha).2 with hlow | hex
  · exact hlow
  obtain ⟨m,hm⟩ := h3
  have hmc : (2:ℤ)^(k+1)-1+1 = ((2:ℤ)^m)^3 := by
    rw [sub_add_cancel,hm,Nat.mul_comm,pow_mul]
  exact False.elim (hex.no_cube (by positivity) hmc)


/-- The same bound, with a cube root in any ordered field, in
particular the real numbers. -/
theorem Weird.power_bound {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {k p q : ℕ} (hw : Weird (2^k*p*q))
    (hk : 1 ≤ k) (hp : Nat.Prime p) (hq : Nat.Prime q) (hp' : 2 < p) (h : p < q)
    (ha : q ≤ excess (2^k*p*q)) {y : K} (hy : 1 ≤ y) (hM : y^3 = (2:K)^(k+1)-1) :
    3*(excess (2^k*p*q) : K) < 3*y^5+y^4 := by
  have hpos : 0 < excess (2^k*p*q) := by omega
  apply power_comparison hy (by exact_mod_cast hpos)
  rw [hM]
  exact_mod_cast (hw.refinement hk hp hq hp' h ha).1

end Iannucci

#print axioms Iannucci.Exceptional.no_cube
#print axioms Iannucci.Strip.refinement
#print axioms Iannucci.Gap.refinement
#print axioms Iannucci.Weird.refinement
#print axioms Iannucci.Weird.cube_index

#print axioms Iannucci.Weird.power_bound
