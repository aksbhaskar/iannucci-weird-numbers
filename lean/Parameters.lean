import Example116

/-! The parameters forced in the last case of the power bound
are also sufficient for weirdness, conditional on primality.
They do not force the inequality a^3 ≥ M^5. -/

namespace Iannucci

set_option maxHeartbeats 480000 in
theorem from_parameters {k M r x p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hm : M = 2^(k+1)-1) (hr : 2 ≤ r) (hx : r^2 < x)
    (hM : M = r*(x+r)) (hP : p = M+x) (hQ : q = r*p+(r+1)) :
    let a := excess (2^k*p*q)
    Weird (2^k*p*q) ∧ a/q = r-1 ∧ a+(x-r^2) = r^2*p := by
  have rp : 0 < r := by omega
  have mp : 0 < M := by rw [hM]; positivity
  have pp := hp.pos
  have r2 : 1 ≤ r^2 := by nlinarith only [hr]
  have xp : 0 < x := by omega
  have p2 : 2 < p := by omega
  have ge : p ≤ r*p := Nat.le_mul_of_pos_left p rp
  have pq : p < q := by omega
  have qp : 0 < q := hq.pos
  let t := x-r^2
  let a := r^2*p-t
  have tx : t+r^2 = x := Nat.sub_add_cancel hx.le
  have tp : 0 < t := by omega
  have sp : p ≤ r^2*p := Nat.le_mul_of_pos_left p r2
  have start : a+t = r^2*p := Nat.sub_add_cancel (by omega)
  have hq1 : r*q = a+x+r := by rw [hQ]; linarith only [start,tx]
  have hq2 : (r-1)*q < a := by
    have e : (r-1)*q+q = r*q := by
      have e := congrArg (fun z : ℕ => z*q) (Nat.sub_add_cancel (show 1 ≤ r by omega))
      dsimp at e
      linarith only [e]
    omega
  have ap : 0 < a := lt_of_le_of_lt (Nat.zero_le _) hq2
  have hj : a/q = r-1 := by
    have lo := (Nat.le_div_iff_mul_le qp).mpr hq2.le
    have hi := (Nat.div_lt_iff_lt_mul qp).mpr (show a < r*q by omega)
    omega
  have endpt : M+t+(a/q)*(r+1) < p := by
    rw [hj]
    have id : (r-1)*(r+1)+1 = r^2 := by
      have e := congrArg (fun z : ℕ => z*(r+1)) (Nat.sub_add_cancel (show 1 ≤ r by omega))
      dsimp at e
      linarith only [e]
    omega
  have eq : a+x*q=M*(p+1) := by
    rw [hQ]
    have e := congrArg (fun z : ℕ => z*p) hM
    dsimp at e
    linarith only [hM,e,start,tx]
  have bm : M+1=2^(k+1) := by omega
  have divs : (2^(k+1)-1)*(p+1)*(q+1)=a+2*(2^k*p*q) := by
    rw [← hm]
    have e := congrArg (fun z : ℕ => z*p*q) bm
    have d := congrArg (fun z : ℕ => z*q) hP
    dsimp at e d
    rw [pow_succ] at e
    linarith only [e,d,eq]
  have hw := by_endpoints (k:=k) (i:=r^2) (t:=t) (u:=r+1) (L:=r)
    hp hq p2 pq (by omega) (by omega) ap divs hQ start tp (by rwa [← hm])
  obtain ⟨hc,hd⟩ := nodiv hp hq p2 pq k
  have hb : 0 < (2:ℕ)^k := by positivity
  have ha : excess (2^k*p*q)=a := by
    unfold excess
    rw [prime_sum hq (mul_pos hb hp.pos) hd,prime_sum hp hb hc,power_sum,divs]
    omega
  dsimp only
  rw [ha]
  exact ⟨hw,hj,start⟩

end Iannucci

#print axioms Iannucci.from_parameters
