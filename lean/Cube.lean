import Near
import Candidates

/-!
At a cube index, the shifted divisor is within one of T. The extremal
polynomial can then be reached only by one explicit pair of primes.
-/

namespace Iannucci
namespace SecondOrder

variable {M p q a x J t u L c i v T j h b : ℤ}

lemma cube_shift (ht : 32 ≤ T) (hj : -1 ≤ j) (hj' : j ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 5)
    (hd : (T+j) ∣ T^3-1+b) : b = j^3+1 := by
  have he : (T+j) ∣ b-1-j^3 := by
    obtain ⟨w,hw⟩ := hd
    exact ⟨w-(T^2-T*j+j^2),by linear_combination hw⟩
  have hz : b-1-j^3 = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he
    interval_cases j <;> norm_num <;> omega
  omega

lemma cube_parameters (S : Strip M p q a x J t u L c i v) (N : Near T J L c v)
    (ht : 32 ≤ T) (hev : (2:ℤ) ∣ T) (hm : M = T^3-1)
    (he : L = T+j) (hh : h = L-(J+1)) :
    -1 ≤ j ∧ j ≤ 1 ∧ h = 2*j+2 ∧
    x = T^2-(j+1)*T+(j^2-j+h) ∧ 0 < M-L*x ∧ M-L*x < x := by
  have hl : T-2 < L := by simpa using N.left
  have hr : L < T+2 := by simpa using N.right
  have hw : T^2-T-4 < (L+1)*(J+1) := by simpa using N.product
  have hj : -1 ≤ j := by omega
  have hj' : j ≤ 1 := by omega
  have lp : 0 < L := by omega
  have hD : L-v+1-c = j^3+1 := by
    apply cube_shift ht hj hj' N.small (N.middle.trans N.large)
    refine ⟨x+J+1,?_⟩
    rw [← he,← hm]
    linear_combination S.total
  have hx : x = T^2-(j+1)*T+(j^2-j+h) := by
    apply mul_left_cancel₀ (show L ≠ 0 by omega)
    have hS := S.total
    rw [he,hm] at hS
    rw [he] at hD hh ⊢
    linear_combination -hS+hD-(T+j)*hh
  have hh0 : j^3+1 ≤ h := by linarith only [N.middle,hD,hh]
  have hh1 : h ≤ 2*j+2 := by
    by_contra! g
    have h1 : J+1 ≤ T-j-3 := by omega
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ L+1 by omega)
    rw [he] at hw h2
    nlinarith only [hw,h2,ht,sq_nonneg (j+2)]
  have hpar : (2:ℤ) ∣ h := by
    obtain ⟨s,hs⟩ := hev
    have hx2 := S.gap.even
    have h1 : (2:ℤ) ∣ T^2-(j+1)*T :=
      ⟨s*(T-j-1),by linear_combination (T-j-1)*hs⟩
    have h2 : (2:ℤ) ∣ j^2-j := by interval_cases j <;> decide
    omega
  have hd : L*x ≤ M := by
    have h0 := S.total
    have h1 := N.middle
    have hj1 := S.size
    nlinarith only [h0,h1,hj1,mul_le_mul_of_nonneg_left hj1 lp.le,lp]
  have hX := (S.nonnegative_bounds hd).2.2.1
  have heq : h = 2*j+2 := by
    interval_cases j
    · norm_num at hh0 hh1 ⊢
      omega
    · norm_num at hh0 hh1 ⊢
      omega
    · norm_num at hh0 hh1 ⊢
      by_contra hn
      have h2 : h = 2 := by omega
      rw [h2] at hx
      rw [show J = T-2 by omega,he] at hX
      nlinarith only [hx,hX,ht]
  refine ⟨hj,hj',heq,hx,?_,?_⟩
  · have h3 := (S.nonnegative_bounds hd).2.1
    have h4 := S.size
    nlinarith only [h3,h4,mul_le_mul_of_nonneg_left h4 lp.le,lp]
  · have h0 : M-L*x = L*(J+1)-(j^3+1) := by linarith only [hD,S.total]
    rw [show J = T-j-3 by omega,he] at h0
    rw [he]
    rw [heq] at hx
    interval_cases j <;> nlinarith only [hx,h0,ht]

lemma cube_step (S : Strip M p q a x J t u L c i v) (N : Near T J L c v)
    (ht : 32 ≤ T) (hm : M = T^3-1)
    (he : L = T+j) (hj : -1 ≤ j) (hj' : j ≤ 1)
    (hh : L-(J+1) = 2*j+2)
    (hx : x = T^2-(j+1)*T+(j^2-j+(2*j+2))) (hd : 0 < M-L*x)
    (hd' : M-L*x < x) : q = L*p+L+1 := by
  have xx := S.gap.size
  have hp := S.gap.sum
  have ht0 := S.first
  have ht1 := S.below
  have hu := S.residue
  have hc : c = 1 := by
    rcases lt_or_gt_of_ne S.coeff.1 with hn | hn
    · have hD : L-v+1-c = j^3+1 := by
        apply cube_shift ht hj hj' N.small (N.middle.trans N.large)
        refine ⟨x+J+1,?_⟩
        rw [← he,← hm]
        linear_combination S.total
      have hv := S.upper
      have h11 : j = 1 := by interval_cases j <;> norm_num at hD <;> omega
      rw [h11] at he hh hx
      have hb : L+2 ≤ -u := by
        by_contra! hyp
        have he1 := mul_le_mul_of_nonneg_right (show -1-L ≤ u by omega) (show 0 ≤ x by omega)
        have pp : 0 ≤ p := by linarith only [hp,xx,S.gap.base]
        have he2 := mul_le_mul_of_nonneg_right (show c ≤ -1 by omega) pp
        nlinarith only [he1,he2,hu,ht1,hd,hp]
      have hx1 := (S.negative_step (by omega) hn).2.2.2.1
      have le1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ J by linarith [S.size])
      have hx2 : J*(L+2)+2 ≤ x := by linarith only [hx1,le1]
      rw [show J = T-4 by omega,he] at hx2
      nlinarith only [hx,hx2,ht]
    · have h := N.coeff
      omega
  rw [hc] at hu
  have lo : L < u := by
    by_contra! hu'
    nlinarith only [hu,ht0,hp,hd,mul_le_mul_of_nonneg_right hu' (show 0 ≤ x by omega)]
  have hi : u < L+2 := by
    by_contra! hu'
    nlinarith only [hu,ht1,hp,hd',mul_le_mul_of_nonneg_right hu' (show 0 ≤ x by omega)]
  linarith only [S.line,show u = L+1 by omega]

end SecondOrder
end Iannucci

#print axioms Iannucci.SecondOrder.cube_shift
#print axioms Iannucci.SecondOrder.cube_parameters
#print axioms Iannucci.SecondOrder.cube_step

namespace Iannucci

variable {M p q a x J t u L c i v T : ℤ}

lemma no_prime_product {q : ℕ} (hq : Nat.Prime q)
    {d f : ℤ} (hd : 1 < d) (hf : 1 < f) (he : (q:ℤ) = d*f) : False := by
  have hk : d < (q:ℤ) := by
    rw [he]
    nlinarith only [mul_lt_mul_of_pos_left hf (show 0 < d by omega)]
  obtain ⟨m,hm⟩ : ∃ m : ℕ, (m:ℤ) = d := ⟨d.toNat,by omega⟩
  have hh : (m:ℤ) ∣ (q:ℤ) := by rw [hm]; exact ⟨f,he⟩
  rcases (Nat.dvd_prime hq).mp (Int.natCast_dvd_natCast.mp hh) with h | h <;> omega

theorem Strip.cube_maximum {q : ℕ} (S : Strip M p q a x J t u L c i v)
    (hq : Nat.Prime q) (ht : 32 ≤ T) (hev : (2:ℤ) ∣ T)
    (hm : M = T^3-1) (hb : envelope T ≤ a) :
    a = envelope T ∧ p = T^3+T^2-T+1 ∧ (q:ℤ) = T*p+T+1 := by
  have N : Near T J L c v := S.near ht (by simpa using hm) (by simpa using hb)
  let j := L-T
  have hj : L = T+j := by unfold j; ring
  obtain ⟨h1,h2,h3,h4,hd,hd'⟩ := SecondOrder.cube_parameters
    S N ht hev hm hj (show L-(J+1) = L-(J+1) from rfl)
  rw [h3] at h4
  have hq1 := SecondOrder.cube_step S N ht hm hj h1 h2 h3 h4 hd hd'
  have hp := S.gap.sum
  have ha := S.gap.excess
  have hA : a = (M-L*x)*(p+1)-x := by
    rw [hq1] at ha
    linear_combination ha
  generalize hj0 : j = z at hj h1 h2 h4
  interval_cases z
  · have he : (q:ℤ) = (T^2-T+1)*(T^2+T-1) := by
      rw [hq1,hp,hm,h4,hj]
      ring
    exact False.elim (no_prime_product hq (by nlinarith only [ht,sq_nonneg (T-1)])
      (by nlinarith only [ht,sq_nonneg T]) he)
  · have hp' : p = T^3+T^2-T+1 := by rw [hp,hm,h4]; ring
    refine ⟨?_,hp',?_⟩
    · rw [hA,hp',hm,h4,hj]
      unfold envelope
      ring
    · rw [hq1,hj]
      ring
  · have he : a = T^5-T^4-9*T^3+2*T^2+4*T-24 := by
      rw [hA,hp,hm,h4,hj]
      ring
    unfold envelope at hb
    have ht2 : 2 ≤ T^2 := by nlinarith only [ht,sq_nonneg (T-2)]
    exfalso
    nlinarith only [he,hb,ht,mul_le_mul_of_nonneg_right ht2 (show 0 ≤ T by omega)]

/-- The exact polynomial upper bound for all cube indices with T ≥ 32,
including the unique possible pair in the case of equality. -/
theorem Weird.cube_envelope {k p q m : ℕ} (hw : Weird (2^k*p*q))
    (hk : 1 ≤ k) (hp : Nat.Prime p) (hq : Nat.Prime q) (hp' : 2 < p) (h : p < q)
    (ha : q ≤ excess (2^k*p*q)) (hm : k+1 = 3*m) (hu : 5 ≤ m) :
    let T := (2:ℤ)^m
    let a := (excess (2^k*p*q) : ℤ)
    a ≤ envelope T ∧ (a = envelope T →
      (p:ℤ) = T^3+T^2-T+1 ∧ (q:ℤ) = T*p+T+1) := by
  let M := (2:ℤ)^(k+1)-1
  let T := (2:ℤ)^m
  let a := (excess (2^k*p*q) : ℤ)
  have G : Gap M p q a (p-M) (a/q) := (hw.lift hk hp hq hp' h).2
  have hj : 1 ≤ a/q := by
    have hap : (q:ℤ) ≤ a := by unfold a; exact_mod_cast ha
    have hj0 := G.jrange.1
    by_contra! he
    have heq : a/q = 0 := by omega
    have hg := G.high
    rw [heq] at hg
    linarith only [hg,hap]
  obtain ⟨t,u,L,c,i,v,S⟩ := G.strip hj
  have hev : (2:ℤ) ∣ T := two_factor (by omega : 0 < m)
  have ht : 32 ≤ T := by
    have h1 := pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) hu
    norm_num at h1
    exact h1
  have hM : M = T^3-1 := by unfold M T; rw [hm,Nat.mul_comm,pow_mul]
  rcases lt_or_ge a (envelope T) with he | he
  · exact ⟨he.le,fun ht' => False.elim (he.ne ht')⟩
  · obtain ⟨he',hp1,hq1⟩ := S.cube_maximum hq ht hev hM he
    exact ⟨he'.le,fun _ => ⟨hp1,hq1⟩⟩

end Iannucci

#print axioms Iannucci.no_prime_product
#print axioms Iannucci.Strip.cube_maximum
#print axioms Iannucci.Weird.cube_envelope
