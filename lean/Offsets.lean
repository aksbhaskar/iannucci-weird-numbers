import Example116

/-! A general construction encompassing the 118-digit example and the
equality family. All quantities are natural numbers. -/

namespace Iannucci

set_option maxHeartbeats 560000 in
theorem offset_family {k p q L x M D J : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hm : M+1 = 2^(k+1)) (hM : M = L*x+D)
    (hP : p = M+x) (hQ : q = L*p+(L+1))
    (hD : J*(L+1) < D) (hd : D ≤ (J+1)*L) (hx : D < x) :
    let a := excess (2^k*p*q)
    Weird (2^k*p*q) ∧ a/q = J ∧ a+(x-D) = D*p := by
  have pp := hp.pos
  have qp := hq.pos
  have lp : 0 < L := by
    by_contra! h
    rw [show L=0 by omega] at hd
    omega
  have dp : 0 < D := by omega
  have mp : 0 < M := by omega
  have p2 : 2 < p := by omega
  have pq : p < q := by
    have := Nat.le_mul_of_pos_left p lp
    omega
  let t := x-D
  let a := D*p-t
  have tD : t+D = x := Nat.sub_add_cancel hx.le
  have tp : 0 < t := by omega
  have dp' := Nat.le_mul_of_pos_left p dp
  have he : a+t = D*p := Nat.sub_add_cancel (by omega)
  have iplus : J*L+1 ≤ D := by nlinarith only [hD]
  have hstep : t+J*(L+1) < x := by omega
  have h1 : J*q < a := by
    rw [hQ]
    nlinarith only [he,mul_le_mul_of_nonneg_right iplus (Nat.zero_le p),hstep,hP,mp]
  have h2 : a < (J+1)*q := by
    rw [hQ]
    nlinarith only [he,mul_le_mul_of_nonneg_right hd (Nat.zero_le p),tp,
      show 0 ≤ (J+1)*(L+1) from Nat.zero_le _]
  have ap : 0 < a := by omega
  have hjj : a/q = J := by
    have hh := (Nat.le_div_iff_mul_le qp).mpr h1.le
    have hhh := (Nat.div_lt_iff_lt_mul qp).mpr h2
    omega
  have hlast : 2^(k+1)-1+t+(a/q)*(L+1) < p := by rw [hjj]; omega
  have aeq : a+x*q = M*(p+1) := by
    rw [hQ]
    have e := congrArg (fun z : ℕ => z*p) hM
    dsimp at e
    linarith only [he,tD,e,hM]
  have hh : (2^(k+1)-1)*(p+1)*(q+1) = a+2*(2^k*p*q) := by
    rw [show 2^(k+1)-1 = M by omega]
    have e1 := congrArg (fun z : ℕ => z*p*q) hm
    have e2 := congrArg (fun z : ℕ => z*q) hP
    dsimp at e1 e2
    rw [pow_succ] at e1
    linarith only [aeq,e1,e2]
  have hw := by_endpoints (k:=k) (a:=a) (i:=D) (t:=t) (u:=L+1) (L:=L)
    hp hq p2 pq (by omega) (by omega) ap hh hQ he tp hlast
  have hs := hw.formula hp hq p2 pq
  have m1 : (M:ℤ)+1 = (2:ℤ)^(k+1) := by exact_mod_cast hm
  have p1 : (p:ℤ) = M+x := by exact_mod_cast hP
  have e1 : (a:ℤ) + x*q = (M:ℤ)*(p+1) := by exact_mod_cast aeq
  rw [← m1,p1] at hs
  rw [p1] at e1
  have hres : excess (2^k*p*q) = a := by
    have heq : (excess (2^k*p*q) : ℤ) = a := by linarith only [hs,e1]
    exact_mod_cast heq
  refine ⟨hw,?_,?_⟩
  · rw [hres]
    exact hjj
  · rw [hres]
    exact he

end Iannucci
#print axioms Iannucci.offset_family
