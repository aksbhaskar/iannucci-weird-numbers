import Weird
import Mathlib.NumberTheory.LucasPrimality


open Finset
namespace Iannucci

/-- Binary modular powering. The first argument bounds the number of bits. -/
def ladder (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, a, e =>
    let w := ladder m k a (e/2)
    (w*w*(if e%2=0 then 1 else a))%m

lemma ladder_spec (m k a e : ℕ) (h : e<2^k) :
    ((ladder m k a e : ℕ) : ZMod m)=(a:ZMod m)^e := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero] at h
    rw [show e=0 by omega]
    simp [ladder]
  | succ k ih =>
    rw [pow_succ] at h
    have h' := ih (e/2) ((Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr h)
    rw [ladder,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,h',← pow_add]
    rcases Nat.mod_two_eq_zero_or_one e with h0|h0
    · rw [if_pos h0,Nat.cast_one,mul_one]
      congr 1
      omega
    · rw [if_neg (show e%2≠0 by omega),← pow_succ]
      congr 1
      omega

def covered (n a k : ℕ) : Prop := ∀ r : ℕ, Nat.Prime r → r∣k → (a:ZMod n)^((n-1)/r)≠1

lemma base_cover {n a : ℕ} : covered n a 1 := fun _ hr h => (hr.not_dvd_one h).elim

lemma factor_cover {n a k d : ℕ} (hd : Nat.Prime d) (C : covered n a k)
    (hl : (n-1)/d<2^256) (h : ladder n 256 a ((n-1)/d)%n ≠ 1%n) : covered n a (d*k) := by
  intro r hr he
  rcases hr.dvd_mul.mp he with h1|h1
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hd).mp h1
    rw [← ladder_spec n 256 a _ hl]
    intro ht
    apply h
    rw [← ZMod.val_natCast,← ZMod.val_natCast,ht,Nat.cast_one]
  · exact C r hr h1

lemma certify {n a : ℕ} (hl : n-1<2^256) (h : ladder n 256 a (n-1)=1)
    (C : covered n a (n-1)) : Nat.Prime n := by
  apply lucas_primality n (a:ZMod n) _ C
  rw [← ladder_spec n 256 a _ hl,h,Nat.cast_one]

end Iannucci

open Finset
namespace Iannucci

-- Direct Lucas certificates. All powers are checked in the Lean kernel.
set_option maxRecDepth 4500
set_option maxHeartbeats 4000000

theorem cert3 : Nat.Prime 3 := by
  apply certify (n:=3) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 3 2 (2*1)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert5 : Nat.Prime 5 := by
  apply certify (n:=5) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 5 2 (2*(2*1))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert7 : Nat.Prime 7 := by
  apply certify (n:=7) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 7 3 (2*(3*1))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert11 : Nat.Prime 11 := by
  apply certify (n:=11) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 11 2 (2*(5*1))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert13 : Nat.Prime 13 := by
  apply certify (n:=13) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 13 2 (2*(2*(3*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert17 : Nat.Prime 17 := by
  apply certify (n:=17) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 17 3 (2*(2*(2*(2*1))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert19 : Nat.Prime 19 := by
  apply certify (n:=19) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 19 2 (2*(3*(3*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert23 : Nat.Prime 23 := by
  apply certify (n:=23) (a:=5) (by decide +kernel) (by decide +kernel)
  change covered 23 5 (2*(11*1))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert11 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert29 : Nat.Prime 29 := by
  apply certify (n:=29) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 29 2 (2*(2*(7*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert43 : Nat.Prime 43 := by
  apply certify (n:=43) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 43 3 (2*(3*(7*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert47 : Nat.Prime 47 := by
  apply certify (n:=47) (a:=5) (by decide +kernel) (by decide +kernel)
  change covered 47 5 (2*(23*1))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert23 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert53 : Nat.Prime 53 := by
  apply certify (n:=53) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 53 2 (2*(2*(13*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert13 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert59 : Nat.Prime 59 := by
  apply certify (n:=59) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 59 2 (2*(29*1))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert29 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert79 : Nat.Prime 79 := by
  apply certify (n:=79) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 79 3 (2*(3*(13*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert13 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert89 : Nat.Prime 89 := by
  apply certify (n:=89) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 89 3 (2*(2*(2*(11*1))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert11 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert97 : Nat.Prime 97 := by
  apply certify (n:=97) (a:=5) (by decide +kernel) (by decide +kernel)
  change covered 97 5 (2*(2*(2*(2*(2*(3*1))))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert103 : Nat.Prime 103 := by
  apply certify (n:=103) (a:=5) (by decide +kernel) (by decide +kernel)
  change covered 103 5 (2*(3*(17*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert17 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert109 : Nat.Prime 109 := by
  apply certify (n:=109) (a:=6) (by decide +kernel) (by decide +kernel)
  change covered 109 6 (2*(2*(3*(3*(3*1)))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert127 : Nat.Prime 127 := by
  apply certify (n:=127) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 127 3 (2*(3*(3*(7*1))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert131 : Nat.Prime 131 := by
  apply certify (n:=131) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 131 2 (2*(5*(13*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert13 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert137 : Nat.Prime 137 := by
  apply certify (n:=137) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 137 3 (2*(2*(2*(17*1))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert17 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert179 : Nat.Prime 179 := by
  apply certify (n:=179) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 179 2 (2*(89*1))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert89 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert181 : Nat.Prime 181 := by
  apply certify (n:=181) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 181 2 (2*(2*(3*(3*(5*1)))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert191 : Nat.Prime 191 := by
  apply certify (n:=191) (a:=19) (by decide +kernel) (by decide +kernel)
  change covered 191 19 (2*(5*(19*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert19 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert281 : Nat.Prime 281 := by
  apply certify (n:=281) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 281 3 (2*(2*(2*(5*(7*1)))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert389 : Nat.Prime 389 := by
  apply certify (n:=389) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 389 2 (2*(2*(97*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert97 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert491 : Nat.Prime 491 := by
  apply certify (n:=491) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 491 2 (2*(5*(7*(7*1))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert971 : Nat.Prime 971 := by
  apply certify (n:=971) (a:=6) (by decide +kernel) (by decide +kernel)
  change covered 971 6 (2*(5*(97*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert97 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert1087 : Nat.Prime 1087 := by
  apply certify (n:=1087) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 1087 3 (2*(3*(181*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert181 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert2549 : Nat.Prime 2549 := by
  apply certify (n:=2549) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 2549 2 (2*(2*(7*(7*(13*1)))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert13 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert4231 : Nat.Prime 4231 := by
  apply certify (n:=4231) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 4231 3 (2*(3*(3*(5*(47*1)))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert47 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert5099 : Nat.Prime 5099 := by
  apply certify (n:=5099) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 5099 2 (2*(2549*1))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert2549 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert5503 : Nat.Prime 5503 := by
  apply certify (n:=5503) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 5503 3 (2*(3*(7*(131*1))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert131 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert8191 : Nat.Prime 8191 := by
  apply certify (n:=8191) (a:=17) (by decide +kernel) (by decide +kernel)
  change covered 8191 17 (2*(3*(3*(5*(7*(13*1))))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert13 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert38299 : Nat.Prime 38299 := by
  apply certify (n:=38299) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 38299 2 (2*(3*(13*(491*1))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert13 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert491 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert121369 : Nat.Prime 121369 := by
  apply certify (n:=121369) (a:=7) (by decide +kernel) (by decide +kernel)
  change covered 121369 7 (2*(2*(2*(3*(13*(389*1))))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert13 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert389 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert364739 : Nat.Prime 364739 := by
  apply certify (n:=364739) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 364739 2 (2*(11*(59*(281*1))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert11 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert59 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert281 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert683357 : Nat.Prime 683357 := by
  apply certify (n:=683357) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 683357 2 (2*(2*(29*(43*(137*1)))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert29 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert43 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert137 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert4201577 : Nat.Prime 4201577 := by
  apply certify (n:=4201577) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 4201577 3 (2*(2*(2*(103*(5099*1)))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert103 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5099 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert77126531 : Nat.Prime 77126531 := by
  apply certify (n:=77126531) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 77126531 2 (2*(5*(13*(13*(47*(971*1))))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert13 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert13 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert47 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert971 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert139699159 : Nat.Prime 139699159 := by
  apply certify (n:=139699159) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 139699159 3 (2*(3*(4231*(5503*1))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert4231 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5503 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert7048144099 : Nat.Prime 7048144099 := by
  apply certify (n:=7048144099) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 7048144099 2 (2*(3*(3*(3*(191*(683357*1))))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert191 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert683357 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert50012298923 : Nat.Prime 50012298923 := by
  apply certify (n:=50012298923) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 50012298923 2 (2*(179*(139699159*1)))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert179 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert139699159 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert634332968911 : Nat.Prime 634332968911 := by
  apply certify (n:=634332968911) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 634332968911 3 (2*(3*(3*(5*(7048144099*1)))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7048144099 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert24060238357699 : Nat.Prime 24060238357699 := by
  apply certify (n:=24060238357699) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 24060238357699 2 (2*(3*(3*(3*(53*(109*(77126531*1)))))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert53 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert109 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert77126531 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert4627319454952584581 : Nat.Prime 4627319454952584581 := by
  apply certify (n:=4627319454952584581) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 4627319454952584581 2 (2*(2*(5*(364739*(634332968911*1)))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert364739 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert634332968911 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert277639167297155074861 : Nat.Prime 277639167297155074861 := by
  apply certify (n:=277639167297155074861) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 277639167297155074861 2 (2*(2*(3*(5*(4627319454952584581*1)))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert4627319454952584581 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert262901106761735309442847373146709 : Nat.Prime 262901106761735309442847373146709 := by
  apply certify (n:=262901106761735309442847373146709) (a:=2) (by decide +kernel) (by decide +kernel)
  change covered 262901106761735309442847373146709 2 (2*(2*(13*(4201577*(50012298923*(24060238357699*1))))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert13 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert4201577 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert50012298923 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert24060238357699 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert166153499473416715567879539828720089 : Nat.Prime 166153499473416715567879539828720089 := by
  apply certify (n:=166153499473416715567879539828720089) (a:=3) (by decide +kernel) (by decide +kernel)
  change covered 166153499473416715567879539828720089 3 (2*(2*(2*(79*(262901106761735309442847373146709*1)))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert79 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert262901106761735309442847373146709 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

theorem cert91343852333181432387729999813313045655457889831 : Nat.Prime 91343852333181432387729999813313045655457889831 := by
  apply certify (n:=91343852333181432387729999813313045655457889831) (a:=6) (by decide +kernel) (by decide +kernel)
  change covered 91343852333181432387729999813313045655457889831 6 (2*(3*(5*(7*(7*(7*(7*(11*(79*(127*(1087*(8191*(38299*(121369*(277639167297155074861*1)))))))))))))))
  refine factor_cover Nat.prime_two ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert3 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert5 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert7 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert11 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert79 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert127 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert1087 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert8191 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert38299 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert121369 ?_ (by decide +kernel) (by decide +kernel)
  refine factor_cover cert277639167297155074861 ?_ (by decide +kernel) (by decide +kernel)
  exact base_cover

end Iannucci


#print axioms Iannucci.ladder_spec
#print axioms Iannucci.factor_cover
#print axioms Iannucci.certify
#print axioms Iannucci.cert166153499473416715567879539828720089
#print axioms Iannucci.cert91343852333181432387729999813313045655457889831
