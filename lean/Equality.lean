import Threshold
import Example116

/-! Two certified equality cases for the second-order polynomial. -/

namespace Iannucci

set_option maxRecDepth 4500
set_option maxHeartbeats 3000000

private theorem border_prime_71 : Nat.Prime 71 := by
  apply certify (n:=71) (a:=7) (by decide +kernel) (by decide +kernel)
  change covered 71 7 (2*(5*(7*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

private theorem border_prime_569 : Nat.Prime 569 := by
  apply certify (n:=569) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 569 3 (2*(2*(2*(71*1))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover border_prime_71 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

private theorem border_prime_4561 : Nat.Prime 4561 := by
  apply certify (n:=4561) (a:=11) (by decide +kernel) (by decide +kernel)
  change covered 4561 11 (2*(2*(2*(2*(3*(5*(19*1)))))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert19 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

private theorem border_prime_11 : Nat.Prime 11 := by
  apply certify (n:=11) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 11 2 (2*(5*1))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

private theorem border_prime_4159 : Nat.Prime 4159 := by
  apply certify (n:=4159) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 4159 3 (2*(3*(3*(3*(7*(11*1))))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover border_prime_11 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

private theorem border_prime_266177 : Nat.Prime 266177 := by
  apply certify (n:=266177) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 266177 3 (2*(2*(2*(2*(2*(2*(4159*1)))))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover border_prime_4159 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

private theorem border_prime_37 : Nat.Prime 37 := by
  apply certify (n:=37) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 37 2 (2*(2*(3*(3*1))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

private theorem border_prime_109 : Nat.Prime 109 := by
  apply certify (n:=109) (a:=6) (by decide +kernel) (by decide +kernel)
  change covered 109 6 (2*(2*(3*(3*(3*1)))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

private theorem border_prime_17035393 : Nat.Prime 17035393 := by
  apply certify (n:=17035393) (a:=5) (by decide +kernel) (by decide +kernel)
  change covered 17035393 5 (2*(2*(2*(2*(2*(2*(2*(3*(11*(37*(109*1)))))))))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover border_prime_11 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover border_prime_37 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover border_prime_109 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem equality_8 :
    let n := 2^8*569*4561
    Nat.Prime 569 ∧ Nat.Prime 4561 ∧ Weird n ∧
    excess n = 26732 ∧ 4561 ≤ excess n ∧ (excess n : ℤ) = envelope (8:ℤ) := by
  have hp := border_prime_569
  have hq := border_prime_4561
  have hw : Weird (2^8*569*4561) := by
    apply by_endpoints (a:=26732) (i:=47) (t:=11) (L:=8) (u:=9) hp hq
    all_goals decide +kernel
  have hh := hw.formula hp hq (by decide) (by decide)
  have he : excess (2^8*569*4561) = 26732 := by
    have h0 : (26732:ℤ) + ((569:ℕ)-((2:ℤ)^(8+1)-1))*(4561:ℕ) =
        ((2:ℤ)^(8+1)-1)*((569:ℕ)+1:ℤ) := by decide +kernel
    have heq : (excess (2^8*569*4561) : ℤ) = 26732 := add_right_cancel (hh.trans h0.symm)
    exact_mod_cast heq
  refine ⟨hp,hq,hw,he,?_,?_⟩
  · change 4561 ≤ excess (2^8*569*4561)
    rw [he]
    decide
  · change (excess (2^8*569*4561) : ℤ) = _
    rw [he]
    decide +kernel

theorem equality_17 :
    let n := 2^17*266177*17035393
    Nat.Prime 266177 ∧ Nat.Prime 17035393 ∧ Weird n ∧
    excess n = 1055924092 ∧ 17035393 ≤ excess n ∧ (excess n : ℤ) = envelope (64:ℤ) := by
  have hp := border_prime_266177
  have hq := border_prime_17035393
  have hw : Weird (2^17*266177*17035393) := by
    apply by_endpoints (a:=1055924092) (i:=3967) (t:=67) (L:=64) (u:=65) hp hq
    all_goals decide +kernel
  have hh := hw.formula hp hq (by decide) (by decide)
  have he : excess (2^17*266177*17035393) = 1055924092 := by
    have h0 : (1055924092:ℤ) + ((266177:ℕ)-((2:ℤ)^(17+1)-1))*(17035393:ℕ) =
        ((2:ℤ)^(17+1)-1)*((266177:ℕ)+1:ℤ) := by decide +kernel
    have heq : (excess (2^17*266177*17035393) : ℤ) = 1055924092 := add_right_cancel (hh.trans h0.symm)
    exact_mod_cast heq
  refine ⟨hp,hq,hw,he,?_,?_⟩
  · change 17035393 ≤ excess (2^17*266177*17035393)
    rw [he]
    decide
  · change (excess (2^17*266177*17035393) : ℤ) = _
    rw [he]
    decide +kernel

end Iannucci

#print axioms Iannucci.equality_8
#print axioms Iannucci.equality_17
