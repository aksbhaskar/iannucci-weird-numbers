import Refinement

/-!
A divisibility condition forced by a large excess. All the estimates in this
file are on integers. The auxiliary variable w is M/r - r².
-/

namespace Iannucci

structure Candidate (n : ℕ) (r w : ℤ) : Prop where
  pos : 0 < n
  size : 2 ≤ r
  lower : r ≤ w
  upper : w ≤ 2*r
  eqn : (2:ℤ)^n = r^3 + r*w + 1

variable {n m l h j : ℕ} {r w s u v z c d e B C T x y : ℤ}

lemma Exceptional.candidate {p q : ℤ} (hn : 0 < n)
    (H : Exceptional ((2:ℤ)^n-1) p q r) :
    ∃ w, Candidate n r w := by
  set M := (2:ℤ)^n-1
  obtain ⟨hr,hl,hh,he,_⟩ := H
  have rp : 0 < r := by omega
  have h1 : M < r*(r+1)^2 := by
    by_contra! h1
    have h2 := mul_self_le_mul_self (show 0 ≤ r*(r+1)^2 by positivity) h1
    nlinarith only [h2,hh,show 0 < r^2*(r+1)^3 by positivity]
  refine ⟨p-M+r-r^2,hn,hr,?_,?_,?_⟩
  · by_contra! h
    nlinarith only [hl,he,rp,mul_lt_mul_of_pos_left h rp]
  · by_contra! h
    have h2 : 2*r+1 ≤ p-M+r-r^2 := by omega
    nlinarith only [he,h1,mul_le_mul_of_nonneg_left h2 rp.le]
  · unfold M at *
    linear_combination he

lemma two_factor (hh : 0 < h) : (2:ℤ) ∣ (2:ℤ)^h := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  exact ⟨2^h, by rw [pow_succ,mul_comm]⟩

lemma Candidate.parity (H : Candidate n r w) : ¬ (2:ℤ) ∣ r ∧ (2:ℤ) ∣ w := by
  obtain ⟨a,ha⟩ := two_factor H.pos
  rw [H.eqn] at ha
  have hr : ¬ (2:ℤ) ∣ r := by
    rintro ⟨b,hb⟩
    have : (2:ℤ) ∣ 1 := by
      refine ⟨a-b*(r^2+w),?_⟩
      linear_combination ha - (r^2+w)*hb
    omega
  refine ⟨hr,?_⟩
  obtain ⟨b,hb⟩ : (2:ℤ) ∣ r-1 := by omega
  refine ⟨a-b*(r^2+r+1+w)-1,?_⟩
  linear_combination ha - (r^2+r+1+w)*hb

lemma odd_cancel_pow (hx : ¬ (2:ℤ) ∣ x) (hy : (2:ℤ)^h ∣ x*y) :
    (2:ℤ)^h ∣ y := by
  obtain ⟨a,ha⟩ : (2:ℤ) ∣ x-1 := by omega
  induction h generalizing y with
  | zero => simp
  | succ h ih =>
    rw [pow_succ] at hy ⊢
    obtain ⟨t,ht⟩ := hy
    have hy2 : (2:ℤ) ∣ y := by
      refine ⟨2^h*t-a*y,?_⟩
      linear_combination ht - y*ha
    obtain ⟨b,rfl⟩ := hy2
    have hb : (2:ℤ)^h ∣ x*b := by
      refine ⟨t,?_⟩
      linarith only [ht]
    obtain ⟨f,hf⟩ := ih hb
    exact ⟨f,by rw [hf]; ring⟩

lemma Candidate.window (H : Candidate n r w) :
    r^3 < (2:ℤ)^n ∧ 27*(2:ℤ)^n < (3*r+2)^3 := by
  have hr := H.size
  rw [H.eqn]
  constructor
  · nlinarith [H.lower]
  · nlinarith [H.upper]

lemma Candidate.step (H : Candidate n r w) (K : Candidate (n+3*h) s u)
    (hh : 0 < h) :
    let B := (2:ℤ)^h
    0 < s-B*r ∧ 3*(s-B*r) < 2*B ∧ ¬ (2:ℤ) ∣ s-B*r := by
  let B := (2:ℤ)^h
  have bp : 0 < B := by unfold B; positivity
  have ht : (2:ℤ)^(n+3*h) = B^3 * 2^n := by
    unfold B
    rw [pow_add,Nat.mul_comm 3 h,pow_mul,mul_comm]
  have hr := H.size
  have hs := K.size
  have h1 : B*r ≤ s := by
    by_contra! e
    have he1 : 3*s+2 ≤ 3*(B*r) := by omega
    have he2 : (3*s+2)^3 ≤ (3*(B*r))^3 := by gcongr
    have hk := K.window.2
    rw [ht] at hk
    nlinarith only [hk,he2,mul_lt_mul_of_pos_left H.window.1 (show 0 < B^3 by positivity)]
  have h2 : 3*s < B*(3*r+2) := by
    by_contra! e
    have he2 : (B*(3*r+2))^3 ≤ (3*s)^3 := by gcongr
    have hk := K.window.1
    rw [ht] at hk
    nlinarith only [hk,he2,mul_lt_mul_of_pos_left H.window.2 (show 0 < B^3 by positivity)]
  have hd : (2:ℤ) ∣ B*r := dvd_mul_of_dvd_left (two_factor hh) r
  have ho := K.parity.1
  change 0 < s-B*r ∧ 3*(s-B*r) < 2*B ∧ ¬ (2:ℤ) ∣ s-B*r
  refine ⟨by omega,by linarith only [h2],by omega⟩

lemma Candidate.division (H : Candidate n r w) (K : Candidate (n+3*h) s u)
    (hc : s = (2:ℤ)^h*r+c) :
    let B := (2:ℤ)^h
    ∃ a : ℤ, s*a = c*B^2*w+c^3-B^3+1 := by
  let B := (2:ℤ)^h
  have he := K.eqn
  rw [pow_add,Nat.mul_comm 3 h,pow_mul,H.eqn] at he
  refine ⟨(B*r)^2-B*r*c+c^2+B^2*w-(s^2+u), ?_⟩
  rw [hc] at he ⊢
  unfold B
  linear_combination he

lemma Candidate.not_two (H : Candidate n r w) (K : Candidate (n+3*h) s u)
    (hh : 0 < h) : 2 < (2:ℤ)^h := by
  have ha := H.size
  have hb := K.size
  have hh2 : (2:ℤ) ≤ 2^h := by
    simpa using pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) (show 1 ≤ h by omega)
  by_contra! hB
  have heq : (2:ℤ)^h = 2 := by omega
  have hstep := H.step K hh
  rw [heq] at hstep
  have hs : s = 2*r+1 := by omega
  have he := K.eqn
  rw [pow_add,Nat.mul_comm 3 h,pow_mul,heq,H.eqn,hs] at he
  have hu := K.lower
  rw [hs] at hu
  nlinarith [H.upper]

end Iannucci

#print axioms Iannucci.Exceptional.candidate
#print axioms Iannucci.Candidate.parity
#print axioms Iannucci.odd_cancel_pow
#print axioms Iannucci.Candidate.window
#print axioms Iannucci.Candidate.step
#print axioms Iannucci.Candidate.division

#print axioms Iannucci.Candidate.not_two
