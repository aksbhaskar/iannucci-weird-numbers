import Quotient
import Refinement
import Example116

open Finset
namespace Iannucci

/-- Read the two manuscripts using only Mathlib notions in the statement.
The divisor sum is taken in the integers, so subtraction is exact.
Cubing avoids any convention about fractional powers. -/
theorem excess_bounds {k p q : ℕ}
    (hk : 1 ≤ k) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp' : 2 < p) (h : p < q)
    (ha : 2^k*p*q < ∑ d ∈ (2^k*p*q).properDivisors, d)
    (hf : ∀ S : Finset ℕ, S ⊆ (2^k*p*q).properDivisors → ∑ d ∈ S, d ≠ 2^k*p*q) :
    let n := 2^k*p*q
    let M : ℤ := 2^(k+1)-1
    let a := (∑ d ∈ n.divisors, (d : ℤ)) - 2*(n : ℤ)
    M < a ∧ 3*a < (M+1)*(M+2) ∧ (p : ℤ) < 2*M ∧
      ((q : ℤ) ≤ a →
        a^3 < M^2*(p : ℤ)^3 ∧ a^3 < 8*M^5 ∧
        a^3 < M^5+a*M^3 ∧ (3 ∣ k+1 → a^3 < M^5) ∧
        (M^5 ≤ a^3 →
          let r := a/q+1
          2 ≤ r ∧ r^3+r^2+r ≤ M ∧ M^2 < ((r+1)*r)^3 ∧
          M = r*(p-M+r) ∧ (q : ℤ) = r*p+(r+1))) := by
  have hw : Weird (2^k*p*q) := ⟨ha,hf⟩
  have hsum : (∑ d ∈ (2^k*p*q).divisors, (d : ℤ)) -
      2*(↑(2^k*p*q : ℕ) : ℤ) = (excess (2^k*p*q) : ℤ) := by
    have gs (s : Finset ℕ) : (↑(∑ d ∈ s, d) : ℤ) = ∑ d ∈ s, (d : ℤ) :=
      map_sum (Nat.castRingHom ℤ) (fun d : ℕ => d) s
    rw [← gs, sub_eq_iff_eq_add]
    exact_mod_cast hw.abundant.2.symm
  obtain ⟨lo,hi⟩ := conjecture_six hk hp hq hp' h ha hf
  have hsmall := (hw.lift hk hp hq hp' h).2.small
  dsimp only at lo hi ⊢
  refine ⟨lo, hi, by omega, ?_⟩
  rw [hsum]
  intro hqle
  have hq' : q ≤ excess (2^k*p*q) := by exact_mod_cast hqle
  obtain ⟨b1,b2⟩ := hw.subquadratic hk hp hq hp' h hq'
  obtain ⟨b3,he⟩ := hw.refinement hk hp hq hp' h hq'
  refine ⟨b1,b2,b3,hw.cube_index hk hp hq hp' h hq',?_⟩
  intro hex
  exact he.resolve_left (not_lt.mpr hex)

-- Supporting certificates for the two smaller primes in Example 4.1.
set_option maxRecDepth 4500
set_option maxHeartbeats 4000000

private theorem small_cert_19 : Nat.Prime 19 := by
  apply certify (n:=19) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 19 2 (2*(3*(3*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

private theorem small_cert_31 : Nat.Prime 31 := by
  apply certify (n:=31) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 31 3 (2*(3*(5*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

private theorem small_cert_71 : Nat.Prime 71 := by
  apply certify (n:=71) (a:=7) (by decide +kernel) (by decide +kernel)
  change covered 71 7 (2*(5*(7*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

private theorem small_cert_683 : Nat.Prime 683 := by
  apply certify (n:=683) (a:=5) (by decide +kernel) (by decide +kernel)
  change covered 683 5 (2*(11*(31*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert11 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover small_cert_31 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

private theorem small_cert_2699 : Nat.Prime 2699 := by
  apply certify (n:=2699) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 2699 2 (2*(19*(71*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover small_cert_19 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover small_cert_71 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

private theorem small_cert_4099 : Nat.Prime 4099 := by
  apply certify (n:=4099) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 4099 2 (2*(3*(683*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover small_cert_683 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

private theorem small_cert_3368353 : Nat.Prime 3368353 := by
  apply certify (n:=3368353) (a:=10) (by decide +kernel) (by decide +kernel)
  change covered 3368353 10 (2*(2*(2*(2*(2*(3*(13*(2699*1))))))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert13 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover small_cert_2699 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

private theorem recognize {k p q a : ℕ} (hw : Weird (2^k*p*q))
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp' : 2 < p) (h : p < q)
    (calcEq : (a : ℤ)+((p : ℤ)-((2 : ℤ)^(k+1)-1))*q =
       ((2 : ℤ)^(k+1)-1)*(p+1)) : excess (2^k*p*q) = a := by
  have e : (excess (2^k*p*q) : ℤ) = (a : ℤ) :=
    add_right_cancel ((hw.formula hp hq hp' h).trans calcEq.symm)
  exact_mod_cast e

/-- Example 4.1. Even the bound with constant 2 fails when J = 0.
Both primes are proved by Lucas certificates. -/
theorem condition_needed :
    let n : ℕ := 2^11 * 4099 * 3368353
    let M : ℕ := 2^12-1
    Nat.Prime 4099 ∧ Nat.Prime 3368353 ∧ Weird n ∧
    excess n = 3316088 ∧ excess n < 3368353 ∧ 8*M^5 < (excess n)^3 := by
  have hw : Weird (2^11 * 4099 * 3368353) := by
    apply by_endpoints (a := 3316088) (i := 809) (t := 3) (L := 821) (u := 3074)
      small_cert_4099 small_cert_3368353
    all_goals decide +kernel
  have hv : excess (2^11 * 4099 * 3368353) = 3316088 := by
    exact recognize hw small_cert_4099 small_cert_3368353 (by decide) (by decide) (by decide +kernel)
  refine ⟨small_cert_4099,small_cert_3368353,hw,hv,?_⟩
  rw [hv]
  decide +kernel

/-- Example 4.2, with the value and ratio expressed using the actual
divisor excess rather than the expanded product formula. -/
theorem large_excess :
    let p : ℕ := 166153499473416715567879539828720089
    let q : ℕ := 91343852333181432387729999813313045655457889831
    let M : ℕ := 2^117-1
    let n : ℕ := 2^116*p*q
    let a := excess n
    Weird n ∧ q ≤ a ∧ a/q = 549755813414 ∧
      (999999999:ℕ)^3*M^5 < (10^9*a)^3 ∧ a^3 < M^5 := by
  have hv : excess (2^116*166153499473416715567879539828720089*
      91343852333181432387729999813313045655457889831) =
      50216813839887803957091331712765711258115829154113812392432 := by
    exact recognize example_116
      cert166153499473416715567879539828720089
      cert91343852333181432387729999813313045655457889831
      (by decide) (by decide) (by decide +kernel)
  dsimp only
  refine ⟨example_116,?_⟩
  rw [hv]
  decide +kernel

end Iannucci

#print axioms Iannucci.excess_bounds
#print axioms Iannucci.condition_needed
#print axioms Iannucci.large_excess
