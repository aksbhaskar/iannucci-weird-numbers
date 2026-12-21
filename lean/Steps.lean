import Quotient

/-! The case Lx ≤ M. These are the step bounds in the proof of
Yu's Theorem 1, expressed in the notation of the companion article. -/

namespace Iannucci
variable {M p q a x J t u L c i v : ℤ}

lemma Strip.positive_step (S : Strip M p q a x J t u L c i v)
    (hc : 0 < c) :
    (L+1)*J+1 ≤ M-L*x ∧ L+1 ≤ u ∧ J+2 ≤ u ∧ J*u+2 ≤ x := by
  have hv := S.lower
  have hl := S.upper
  obtain ⟨h1,h2,h3⟩ := S.plus hc
  have h4 : L+c ≤ c*(L+1) := by nlinarith
  refine ⟨?_,by omega,by omega,h3⟩
  linarith [S.total]

lemma Strip.negative_step (S : Strip M p q a x J t u L c i v)
    (hd : L*x ≤ M) (hc : c < 0) :
    (L+1)*J+1 ≤ M-L*x ∧ L+1 ≤ -u ∧ J+2 ≤ -u ∧ J*(-u)+2 ≤ x ∧ J+3 ≤ L := by
  have hj := S.size
  have hv := S.lower
  have hl := S.upper
  have hx := S.gap.size
  have hp := S.gap.sum
  have hb := S.below
  have hf := S.final
  have ht := S.residue
  have h1 : (L+1)*x ≤ p := by linarith
  have h2 : (-c)*(L+1) < -u := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ x by omega)
    nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ -c by omega),hb,ht]
  have h3 : (L+1)*(x+J) < p := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ -c by omega)
    have h4 := mul_le_mul_of_nonneg_right (show (-c)*(L+1) ≤ -u-1 by omega)
      (show 0 ≤ x+J by omega)
    nlinarith only [hf,ht,h4,hj]
  have h4 : (L+1)*J+1 ≤ M-L*x := by linarith
  have h5 : J+3 ≤ L := by linarith [S.total]
  have h6 : L+1 ≤ -u := by nlinarith
  exact ⟨h4,h6,by omega,by rw [mul_neg]; omega,h5⟩

lemma Strip.nonnegative_bounds (S : Strip M p q a x J t u L c i v)
    (hd : L*x ≤ M) :
    a < M*((L+1)*(J+1)) ∧ (L+1)*J+1 ≤ M-L*x ∧
    J*(L+1)+2 ≤ x ∧ J*(J+2)+2 ≤ x ∧
    (L = J+1 → x < J*(J+3)+2 → q = L*p+(L+1) ∧ M = L*(x+L)) := by
  have hj := S.size
  have hv := S.lower
  have hl := S.upper
  have hx := S.gap.size
  have hp := S.gap.sum
  have hm := S.gap.base
  have h1 : i ≤ L*(J+1) := by linarith [S.link]
  have h2 : L*p ≤ M*(L+1) := by rw [hp]; linarith
  have h3 : a < M*((L+1)*(J+1)) := by
    nlinarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ p by omega),
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ J+1 by omega),S.start,S.first]
  rcases lt_or_gt_of_ne S.coeff.1 with hc | hc
  · obtain ⟨d,e,f,g,h⟩ := S.negative_step hd hc
    exact ⟨h3,d,by nlinarith,by nlinarith,by omega⟩
  obtain ⟨d,e,f,g⟩ := S.positive_step hc
  refine ⟨h3,d,by nlinarith,by nlinarith,?_⟩
  intro he hs
  have hu : u = L+1 := by
    by_contra h
    have : J+3 ≤ u := by omega
    nlinarith
  obtain ⟨k1,k2,_⟩ := S.plus hc
  have c1 : c = 1 := by nlinarith
  have v1 : v = L := by omega
  constructor
  · linarith [S.line]
  · nlinarith [S.total]

end Iannucci

#print axioms Iannucci.Strip.positive_step
#print axioms Iannucci.Strip.negative_step
#print axioms Iannucci.Strip.nonnegative_bounds
