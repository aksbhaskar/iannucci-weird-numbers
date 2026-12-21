import Cube
import Example116

/-! The converse construction for the polynomial envelope, with ordinary
prime hypotheses. The proof uses only the two endpoints of the progression. -/

namespace Iannucci

set_option maxHeartbeats 650000 in
theorem envelope_pair {k p q T : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hT : 8 ≤ T)
    (hm : 2^(k+1) = T^3) (hP : p+T = T^3+T^2+1) (hQ : q = T*p+T+1) :
    let n := 2^k*p*q
    Weird n ∧ q ≤ excess n ∧ (excess n : ℤ) = envelope (T:ℤ) := by
  let M := 2^(k+1)-1
  let J := T-3
  let i := T^2-2*T-1
  let a := i*p-(T+3)
  have hT1 : 1 ≤ T := by omega
  have hT2 : 8*T ≤ T^2 := by nlinarith only [Nat.mul_le_mul_left T hT]
  have hT3 : 8*T^2 ≤ T^3 := by nlinarith only [Nat.mul_le_mul_left (T^2) hT]
  have hM : M+1 = T^3 := by unfold M; omega
  have hm0 : M+1 = 2^(k+1) := hM.trans hm.symm
  have mpos : 0 < M := by omega
  have pm : M < p := by omega
  have h2 : 2 < p := by omega
  have pp : 0 < p := hp.pos
  have qp : 0 < q := hq.pos
  have ge : 8*p ≤ T*p := Nat.mul_le_mul_right p hT
  have pg : p < q := by omega
  have hi : i+2*T+1 = T^2 := by unfold i; omega
  have hj : J+3 = T := by unfold J; omega
  have ip : p ≤ i*p := Nat.le_mul_of_pos_left p (show 0 < i by omega)
  have ha : a+(T+3) = i*p := Nat.sub_add_cancel (by omega)
  have hpos : 0 < a := by omega
  have heq : (J+1)*q = a+p+T^2+1 := by
    rw [hQ]
    have e1 := congrArg (fun z : ℕ => z*p) hi
    have e2 := congrArg (fun z : ℕ => z*(T*p+T+1)) hj
    dsimp at e1 e2
    linarith only [ha,e1,e2]
  have hlow : J*q ≤ a := by
    nlinarith only [ge,hQ,heq,hP,hT,hT2,hT3]
  have hqa : q ≤ a := (Nat.le_mul_of_pos_left q (show 0 < J by omega)).trans hlow
  have hdiv : a/q = J := by
    have hlo := (Nat.le_div_iff_mul_le qp).mpr hlow
    have hhi := (Nat.div_lt_iff_lt_mul qp).mpr (show a < (J+1)*q by omega)
    omega
  have last : M+(T+3)+(a/q)*(T+1) < p := by
    rw [hdiv]
    have e := congrArg (fun z : ℕ => z*(T+1)) hj
    dsimp at e
    linarith only [e,hP,hM]
  have et : a+p*q = M*(p+1)+M*q := by
    rw [hQ]
    have d : M+T^2+2 = p+T := by omega
    have e1 := congrArg (fun z : ℕ => z*p) hi
    have e2 := congrArg (fun z : ℕ => z*(T*p+T+1)) d
    have e3 := congrArg (fun z : ℕ => z*(p+1)) hM
    dsimp at e1 e2 e3
    linarith only [ha,e1,e2,e3,hP,hM]
  have de : M*(p+1)*(q+1) = a+2*(2^k*p*q) := by
    have e := congrArg (fun z : ℕ => z*p*q) hm0
    dsimp at e
    rw [pow_succ] at e
    linarith only [et,e]
  have hw := by_endpoints (k:=k) (a:=a) (i:=i) (t:=T+3) (L:=T) (u:=T+1)
    hp hq h2 pg pm mpos hpos de (by linarith only [hQ]) ha (by omega) last
  have hex := hw.formula hp hq h2 pg
  have mt : ((2:ℤ)^(k+1)-1) = (M:ℤ) := by
    have : (M:ℤ)+1 = (2:ℤ)^(k+1) := by exact_mod_cast hm0
    linarith only [this]
  rw [mt] at hex
  have ee : (a:ℤ)+p*q = (M:ℤ)*(p+1)+M*q := by exact_mod_cast et
  have he : excess (2^k*p*q) = a := by
    have : (excess (2^k*p*q) : ℤ) = a := by linarith only [hex,ee]
    exact_mod_cast this
  refine ⟨hw,by rw [he]; exact hqa,?_⟩
  change (excess (2^k*p*q) : ℤ) = _
  rw [he]
  have h1 : (a:ℤ)+(T+3) = (i:ℤ)*p := by exact_mod_cast ha
  have h3 : (p:ℤ) = (T:ℤ)^3+T^2-T+1 := by
    have e : (p:ℤ)+T = (T:ℤ)^3+T^2+1 := by exact_mod_cast hP
    linarith only [e]
  have h4 : (i:ℤ) = (T:ℤ)^2-2*T-1 := by
    have e : (i:ℤ)+2*T+1 = (T:ℤ)^2 := by exact_mod_cast hi
    linarith only [e]
  rw [h3,h4] at h1
  unfold envelope
  linear_combination h1

/-- The stated estimate in terms of M alone follows by taking Y³=M.
This version is valid in any ordered commutative ring. -/
lemma envelope_power {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {T Y a : K} (ht : 1 ≤ T) (hy : 0 ≤ Y) (hm : Y^3 = T^3-1)
    (ha : a ≤ envelope T) : a < Y^5-Y^4 := by
  have tp : 0 < T := lt_of_lt_of_le zero_lt_one ht
  have h1 : Y < T := by
    apply (pow_lt_pow_iff_left₀ hy tp.le (show 3 ≠ (0:ℕ) by decide)).mp
    linarith only [hm]
  have h2 : Y^2 ≤ T^2 := by gcongr
  have h3 : Y^4 ≤ T^4 := by gcongr
  have h4 : T^5-Y^5 ≤ 2*T^2 := by
    have he1 := congrArg (fun z => T^2*z) hm
    have he2 := congrArg (fun z => Y^2*z) hm
    dsimp at he1 he2
    nlinarith only [he1,he2,h2,mul_le_mul_of_nonneg_left h1.le
      (show 0 ≤ T^2*Y^2 by positivity)]
  unfold envelope at ha
  nlinarith only [ha,h3,h4,ht,mul_le_mul_of_nonneg_left ht (sq_nonneg T)]

end Iannucci

#print axioms Iannucci.envelope_pair
#print axioms Iannucci.envelope_power
