import Candidates

/-!
A determinant estimate for three of the necessary divisibility conditions.
B and T are the consecutive powers of two, C is their product.
-/

namespace Iannucci
namespace Spacing

variable {n m l h j : ℕ} {a b r w s u v z c d e B C T : ℤ}

lemma determinant_nonzero (hT : T = (2:ℤ)^j) (ht : 2 < T)
    (hC : C = B*T) (he : d = T*c+e) (ep : 0 < e) (eh : 3*e < 2*T)
    (co : ¬ (2:ℤ) ∣ c) (ho : ¬ (2:ℤ) ∣ d)
    (hb : z*b = d*C^2*w+d^3-C^3+1) : T*d*a-c*b ≠ 0 := by
  intro hzero
  have h1 : T ∣ c*b := ⟨d*a, by linarith only [hzero]⟩
  have h2 : T ∣ b := by
    rw [hT] at h1 ⊢
    exact odd_cancel_pow co h1
  obtain ⟨t,htb⟩ := h2
  have h3 : T ∣ (d^2-d+1)*(d+1) := by
    refine ⟨z*t-d*B^2*T*w+B^3*T^2,?_⟩
    rw [hC,htb] at hb
    linear_combination -hb
  have h4 : ¬ (2:ℤ) ∣ d^2-d+1 := by
    obtain ⟨k,hk⟩ : (2:ℤ) ∣ d-1 := by omega
    have : (2:ℤ) ∣ d^2-d := ⟨d*k,by linear_combination d*hk⟩
    omega
  have h5 : T ∣ d+1 := by
    rw [hT] at h3 ⊢
    exact odd_cancel_pow h4 h3
  have h6 : T ∣ e+1 := by
    obtain ⟨t1,ht1⟩ := h5
    exact ⟨t1-c, by linear_combination ht1-he⟩
  have h7 := Int.le_of_dvd (show 0 < e+1 by omega) h6
  omega

lemma determinant_even (hT : T = (2:ℤ)^j) (hj : 0 < j)
    (hC : C = B*T) (ho : ¬ (2:ℤ) ∣ d) (zo : ¬ (2:ℤ) ∣ z)
    (hb : z*b = d*C^2*w+d^3-C^3+1) : (2:ℤ) ∣ T*d*a-c*b := by
  have hd : (2:ℤ) ∣ T := hT.symm ▸ two_factor hj
  have hdc : (2:ℤ) ∣ C := hC.symm ▸ dvd_mul_of_dvd_right hd B
  obtain ⟨t,ht⟩ := hdc
  obtain ⟨k,hk⟩ : (2:ℤ) ∣ d+1 := by omega
  have h1 : (2:ℤ)^1 ∣ z*b := by
    rw [pow_one]
    refine ⟨t*(d*C*w-C^2)+k*(d^2-d+1),?_⟩
    linear_combination hb + (d*C*w-C^2)*ht + (d^2-d+1)*hk
  have h2 := odd_cancel_pow zo h1
  rw [pow_one] at h2
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd d) a)
    (dvd_mul_of_dvd_right h2 c)

lemma quotient_bounds (hr : 2 ≤ r) (hl : r ≤ w) (hu : w ≤ 2*r)
    (cp : 0 < C) (dp : 0 < d) (dh : d < C)
    (hb : (C*r+d)*b = d*C^2*w+d^3-C^3+1) :
    2*C*d-C^2 ≤ 2*b ∧ b < 2*C*d := by
  have zp : 0 < C*r+d := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ zp
    have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ d*C^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hr (show 0 ≤ C^3 by positivity)
    have h3 := mul_nonneg dp.le (sq_nonneg (C-d))
    have h4 : 0 < d^3 := by positivity
    nlinarith only [h1,h2,h3,h4,hb]
  · apply lt_of_mul_lt_mul_left _ zp.le
    have h1 := mul_le_mul_of_nonneg_left hu (show 0 ≤ d*C^2 by positivity)
    have h2 : d^3 < C^3 := by gcongr
    have h3 : 0 < C*d^2 := by positivity
    nlinarith only [h1,h2,h3,hb]

lemma factor_bounds (bp : 0 < B) (cp : 0 < C)
    (hp : 0 < c) (hc : 3*c < 2*B)
    (dp : 0 < d) (hd : 3*d < 2*C) (he : T*c < d)
    (hlo : 2*C*d-C^2 ≤ 2*b) (hhi : b < 2*C*d) (tp : 0 < T) :
    0 < B*C^2+c*(d*(T*c+d)-b) ∧
    2*(B*C^2+c*(d*(T*c+d)-b)) < 3*B*C^2 := by
  have h1 : 4*(d*(T*c+d)-b) < 3*C^2 := by
    have k := mul_nonneg (show 0 ≤ 2*C-3*d by omega) (show 0 ≤ C+6*d by omega)
    nlinarith only [k,hlo,mul_lt_mul_of_pos_left he dp,sq_pos_of_pos cp]
  have h2 : 3*(d*(T*c+d)-b) > -(4*C^2) := by
    have h3 : 0 < d*(T*c+d) := by positivity
    nlinarith only [h3,hhi,mul_lt_mul_of_pos_left hd cp]
  constructor
  · nlinarith only [mul_lt_mul_of_pos_left h2 hp,
      mul_lt_mul_of_pos_right hc (sq_pos_of_pos cp), show 0 < B*C^2 by positivity]
  · nlinarith only [mul_lt_mul_of_pos_left h1 hp,mul_lt_mul_of_pos_right hc (sq_pos_of_pos cp)]

lemma determinant_bounds (hr : 2 ≤ r) (hl : r ≤ w) (hu : w ≤ 2*r)
    (bp : 0 < B) (tp : 0 < T) (hC : C = B*T)
    (hp : 0 < c) (hc : 3*c < 2*B)
    (dp : 0 < d) (hd : 3*d < 2*C) (het : d = T*c+e)
    (ep : 0 < e) (eh : 3*e < 2*T)
    (ha : (B*r+c)*a = c*B^2*w+c^3-B^3+1)
    (hb : (C*r+d)*b = d*C^2*w+d^3-C^3+1) :
    -(T*B*C^2) < T*(B*r+c)*(T*d*a-c*b) ∧
    T*(B*r+c)*(T*d*a-c*b) < T*B*C^2 := by
  have cp : 0 < C := by rw [hC]; positivity
  obtain ⟨hlo,hhi⟩ := quotient_bounds hr hl hu cp dp (by omega) hb
  obtain ⟨fp,fh⟩ := factor_bounds bp cp hp hc dp hd (by omega : T*c < d) hlo hhi tp
  let F := B*C^2+c*(d*(T*c+d)-b)
  have heq : T*(B*r+c)*(T*d*a-c*b) = T^2*d-c-e*F := by
    unfold F
    rw [hC] at hb ⊢
    rw [show e = d-T*c by omega]
    linear_combination T^2*d*ha-c*hb
  have b1 : 1 ≤ B := by omega
  have t1 : 1 ≤ T := by omega
  have k1 : 0 < T^2*d-c := by
    have h1 := mul_le_mul_of_nonneg_right t1 hp.le
    have h2 : 1 ≤ T^2 := by nlinarith
    nlinarith only [h1,het,ep,mul_le_mul_of_nonneg_right h2 dp.le]
  have k2 : T^2*d-c < T*B*C^2 := by
    have h1 : T ≤ B*C := by
      rw [hC]
      nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ B^2 by nlinarith) tp.le]
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ T*C by positivity)
    nlinarith only [h2,hp,mul_lt_mul_of_pos_left (show d < C by omega) (sq_pos_of_pos tp)]
  have h1 : 0 < e*F := mul_pos ep fp
  have h2 : e*F < T*B*C^2 := by
    unfold F
    nlinarith only [mul_lt_mul_of_pos_left fh ep,
      mul_lt_mul_of_pos_right eh (show 0 < B*C^2 by positivity)]
  rw [heq]
  constructor <;> linarith only [k1,k2,h1,h2]

lemma three_steps (H : Candidate n r w) (K : Candidate (n+3*h) s u)
    (L : Candidate (n+3*h+3*j) v z) (hh : 0 < h) (hj : 0 < j) :
    3*n+3 < 2*(n+3*h+3*j) := by
  let B := (2:ℤ)^h
  let T := (2:ℤ)^j
  let C := (2:ℤ)^(h+j)
  have cp : 0 < C := by unfold C; positivity
  have bp : 0 < B := by unfold B; positivity
  have tp : 0 < T := by unfold T; positivity
  have ht : 2 < T := K.not_two L hj
  have hC : C = B*T := pow_add _ _ _
  have L' : Candidate (n+3*(h+j)) v z := by
    rw [show n+3*(h+j) = n+3*h+3*j by omega]
    exact L
  let c := s-B*r
  let d := v-C*r
  let e := v-T*s
  have hs : s = B*r+c := by unfold c; ring
  have hv : v = C*r+d := by unfold d; ring
  have he : d = T*c+e := by unfold d e c; rw [hC]; ring
  obtain ⟨hc,hc',co⟩ := H.step K hh
  obtain ⟨hd,hd',ho⟩ := H.step L' (by omega)
  obtain ⟨ep,eh,_⟩ := K.step L hj
  obtain ⟨a,ha⟩ := H.division K hs
  obtain ⟨b,hb⟩ := H.division L' hv
  let D := T*d*a-c*b
  have ne : D ≠ 0 := determinant_nonzero rfl ht hC he ep eh co ho hb
  have ev : (2:ℤ) ∣ D := determinant_even rfl hj hC ho L.parity.1 hb
  rw [hs] at ha
  rw [hv] at hb
  obtain ⟨hl,hh'⟩ := determinant_bounds H.size H.lower H.upper bp tp hC hc hc' hd hd' he ep eh ha hb
  have hr := H.size
  have hc0 : 0 < c := hc
  have hprod : 0 < T*(B*r+c) := by positivity
  have hr2 : 2*T*(B*r+c) < T*B*C^2 := by
    rcases (show D ≤ -2 ∨ 2 ≤ D by omega) with lo | hi
    · unfold D at lo
      nlinarith only [hl,mul_le_mul_of_nonneg_left lo hprod.le]
    · unfold D at hi
      nlinarith only [hh',mul_le_mul_of_nonneg_left hi hprod.le]
  have hr3 : 2*r < C^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ T*B by positivity)
    nlinarith only [hr2,show 0 < T*c by positivity]
  have h2 : (2:ℤ) ∣ C^2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left (two_factor (show 0 < h+j by omega)) C
  have he1 : 2*(r+1) ≤ C^2 := by omega
  have h3 : (2:ℤ)^n < (r+1)^3 := by nlinarith only [H.window.2,hr,sq_nonneg r]
  have hpow : (2:ℤ)^(n+3) < (2:ℤ)^((h+j)*6) := by
    rw [pow_add,pow_mul]
    have h4 : (2*(r+1))^3 ≤ (C^2)^3 := by gcongr
    change (2:ℤ)^n * 2^3 < C^6
    nlinarith only [h3,h4]
  have := (pow_lt_pow_iff_right₀ (show (1:ℤ) < 2 by decide)).mp hpow
  omega

theorem gap (H : Candidate n r w) (K : Candidate m s u) (L : Candidate l v z)
    (hnm : n < m) (hml : m < l) (e1 : n % 3 = m % 3) (e2 : m % 3 = l % 3) :
    3*n+3 < 2*l := by
  obtain ⟨h,hh,rfl⟩ : ∃ h, 0 < h ∧ m = n+3*h := ⟨m/3-n/3,by omega,by omega⟩
  obtain ⟨j,hj,rfl⟩ : ∃ j, 0 < j ∧ l = n+3*h+3*j := ⟨l/3-(n+3*h)/3,by omega,by omega⟩
  exact three_steps H K L hh hj

end Spacing
end Iannucci

#print axioms Iannucci.Spacing.determinant_nonzero
#print axioms Iannucci.Spacing.determinant_even
#print axioms Iannucci.Spacing.quotient_bounds
#print axioms Iannucci.Spacing.factor_bounds
#print axioms Iannucci.Spacing.determinant_bounds
#print axioms Iannucci.Spacing.three_steps
#print axioms Iannucci.Spacing.gap
