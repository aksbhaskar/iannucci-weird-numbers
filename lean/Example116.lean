import Remainders
import Shortlist
import Lucas


open Finset
namespace Iannucci

/-- A compact witness for an actual weird number. All endpoints are
natural numbers here, so a positive step suffices. -/
theorem by_endpoints {k p q a i t u L : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp' : 2<p) (h : p<q) (hm : 2^(k+1)-1<p) (hm' : 0<(2:ℕ)^(k+1)-1)
    (ha : 0<a) (he : (2^(k+1)-1)*(p+1)*(q+1)=a+2*(2^k*p*q))
    (hf : q=L*p+u) (hg : a+t=i*p)
    (ht : 0<t) (hu : 2^(k+1)-1+t+(a/q)*u<p) :
    Weird (2^k*p*q) := by
  obtain ⟨hc,hd⟩ := nodiv hp hq hp' h k
  have hb : 0<(2:ℕ)^k := by positivity
  have h1 : (∑ d ∈ (2^k*p*q).divisors, d)=a+2*(2^k*p*q) := by
    rw [prime_sum hq (mul_pos hb hp.pos) hd,prime_sum hp hb hc,power_sum,he]
  apply (exact_test hp hq hp' h hm ha h1).mpr
  intro j hj
  have h2 := Nat.mul_le_mul_right u hj
  have h3 := (Nat.le_div_iff_mul_le hq.pos).mp hj
  have g : (↑(2^(k+1)-1 : ℕ) : ℤ) < ((a:ℤ)-(j:ℤ)*q)%p := by
    apply endpoint_suffices (J:=(a/q:ℕ)) (i:=i) (t:=t) (L:=L) (u:=u)
      (x:=(p:ℤ)-↑(2^(k+1)-1 : ℕ)) (by omega) (by omega) (by exact_mod_cast hg)
      (by exact_mod_cast hf) (by omega) (by omega) (by positivity) _ (by omega) (by omega)
    rw [← Nat.cast_mul]
    omega
  rw [← Nat.cast_mul,← Nat.cast_sub h3] at g
  exact_mod_cast g

end Iannucci


open Finset
namespace Iannucci
/-- The 118-digit example. -/
theorem example_116 :
    Weird (2^116*166153499473416715567879539828720089*91343852333181432387729999813313045655457889831) := by
  apply by_endpoints (a:=50216813839887803957091331712765711258115829154113812392432)
    (i:=302231454643073037894105) (t:=260584255782913)
    (L:=549755813887) (u:=549755813888)
    cert166153499473416715567879539828720089 cert91343852333181432387729999813313045655457889831
  all_goals decide +kernel

theorem example_value :
    Weird 1260864198286916833408915182866534108398989868722181870700945970055446208613461603286468905629652673832103786550657024 := by
  exact example_116

theorem example_ratio :
    let M : ℕ := 2^117 - 1
    let p : ℕ := 166153499473416715567879539828720089
    let q : ℕ := 91343852333181432387729999813313045655457889831
    let a : ℕ := M*(p+1)*(q+1)-2*(2^116*p*q)
    (999999999:ℕ)^3*M^5<(10^9*a)^3 ∧ a^3<M^5 ∧ a/q=549755813414 := by
  decide +kernel

end Iannucci


#print axioms Iannucci.by_endpoints
#print axioms Iannucci.example_116
#print axioms Iannucci.example_value
#print axioms Iannucci.example_ratio
