import Threshold

/-!
Reduction of a possible large excess to one of six shifted divisibilities.
The hypotheses describe actual weird numbers in Weird.near_divisor.
-/

namespace Iannucci

variable {M p q a x J t u L c i v : ℤ}

/-- A direct estimate when the step has passed M. -/
lemma Strip.negative_square (S : Strip M p q a x J t u L c i v)
    (hd : M < L*x) : a^2 < 8*M^3 := by
  have hj := S.size
  have hx := S.gap.size
  have hs := S.gap.small
  have ha := S.gap.positive
  have hp := S.gap.sum
  have jp : 0 < J := by omega
  have xp : 0 < x := by omega
  have mp : 0 < M := by omega
  have pp : 0 < p := by omega
  have qp : 0 < q := by linarith only [pp,S.gap.larger]
  have hi : i ≤ |c| := by linarith only [S.link,S.total,hd,neg_le_abs c]
  have hi' : a < |c| * p := by
    nlinarith only [S.first,S.start,mul_le_mul_of_nonneg_right hi pp.le]
  have ja : J*a < 2*x^2 := by
    nlinarith only [mul_lt_mul_of_pos_left hi' jp, S.coeff.2.1,
      mul_le_mul_of_nonneg_left (show p ≤ 2*M by omega) (show 0 ≤ J * |c| by positivity)]
  have xq : x*q < 2*M^2 := by
    nlinarith only [S.gap.excess,ha,mul_le_mul_of_nonneg_left (show p+1 ≤ 2*M by omega) mp.le]
  have aq : a < 2*J*q := by
    nlinarith only [S.gap.high,mul_le_mul_of_nonneg_right hj qp.le]
  have xa : x*a < 4*J*M^2 := by
    nlinarith only [mul_lt_mul_of_pos_left aq xp,mul_lt_mul_of_pos_left xq jp]
  apply lt_of_mul_lt_mul_left _ jp.le
  nlinarith only [mul_lt_mul_of_pos_right ja ha,mul_lt_mul_of_pos_left xa xp,
    mul_lt_mul_of_pos_left hs (show 0 < J*M^2 by positivity)]

lemma Strip.small_coefficient (S : Strip M p q a x J t u L c i v)
    (hd : L*x ≤ M) (hh : M < 2*L*(L+1)*J) : c ≤ 1 ∧ J+1 ≤ L := by
  have hj := S.size
  have hl := S.upper
  have lp : 0 < L := by linarith [S.lower]
  rcases lt_or_gt_of_ne S.coeff.1 with hc | hc
  · have hlb := (S.negative_step hd hc).2.2.2.2
    omega
  obtain ⟨hu,hv,hx⟩ := S.plus hc
  have hc1 : c ≤ 1 := by
    by_contra! h
    have hu2 : 2*(L+1) ≤ u := by
      nlinarith only [hu,mul_le_mul_of_nonneg_right (show 2 ≤ c by omega)
        (show 0 ≤ L+1 by omega)]
    have hx2 : 2*J*(L+1) ≤ x := by
      nlinarith only [hx,mul_le_mul_of_nonneg_left hu2 (show 0 ≤ J by omega)]
    nlinarith only [hd,hh,mul_le_mul_of_nonneg_left hx2 lp.le]
  omega

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {T : K}

/-- The threshold localizes L and bounds the nonnegative shift
b = L - v + 1 - c by L - (J+1). -/
structure Near (T : K) (J L c v : ℤ) : Prop where
  left : T-2 < L
  right : (L:K) < T+2
  product : T^2-T-4 < ((L:K)+1)*(J+1)
  coeff : c ≤ 1
  small : 0 ≤ L-v+1-c
  middle : L-v+1-c ≤ L-(J+1)
  large : L-(J+1) ≤ 5

lemma Strip.near (S : Strip M p q a x J t u L c i v)
    (ht : 32 ≤ T) (hm : (M:K) = T^3-1) (ha : envelope T ≤ (a:K)) :
    Near T J L c v := by
  obtain ⟨hA,hB,hC,_⟩ := SecondOrder.threshold ht hm ha
  have mp : 0 < (M:K) := by exact_mod_cast (show 0 < M by linarith [S.gap.base])
  have hd : L*x ≤ M := by
    by_contra! h
    have he : (a:K)^2 < 8*(M:K)^3 := by exact_mod_cast S.negative_square h
    have h1 := mul_self_lt_mul_self (show 0 ≤ (M:K)*(T^2-T-4) from (mul_pos mp hB).le) hA
    nlinarith only [h1,he,mul_lt_mul_of_pos_left hC (sq_pos_of_pos mp)]
  obtain ⟨hW,hD,hx,hx',_⟩ := S.nonnegative_bounds hd
  have hl : 1 ≤ L := le_trans S.lower S.upper
  have hr : 2 ≤ J+1 := by linarith [S.size]
  have hp : 0 ≤ L := by omega
  have h1 : L*(J+1)^2 ≤ M := by
    nlinarith only [hd,hp,mul_le_mul_of_nonneg_left hx' hp]
  have h2 : (J+1-1)*(L+1)^2 ≤ M := by
    nlinarith only [hD,hp,mul_le_mul_of_nonneg_left hx hp]
  have hw : T^2-T-4 < ((L:K)+1)*(J+1) := by
    apply lt_of_mul_lt_mul_left _ mp.le
    have hw' : (a:K) < M*(((L:K)+1)*(J+1)) := by exact_mod_cast hW
    exact lt_trans hA hw'
  have lc : (1:K) ≤ L := by exact_mod_cast hl
  obtain ⟨_,hhi,hlo,hprod⟩ := SecondOrder.coarse (r := (J:K)+1)
    ht hm mp lc (by exact_mod_cast hr) hw (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hs : M < 2*L*(L+1)*J := by
    have k : (M:K) < 2*L*((L:K)+1)*J := by nlinarith only [hprod,hm]
    exact_mod_cast k
  obtain ⟨hc,hj⟩ := S.small_coefficient hd hs
  have hleft := SecondOrder.close ht lc (by exact_mod_cast hj : (J:K)+1 ≤ L) hw
  have hh : L-(J+1) < 6 := by
    have h : (L:K)-((J:K)+1) < 6 := by linarith only [hhi,hlo]
    exact_mod_cast h
  have hp' := S.upper
  exact ⟨hleft,hhi,hw,hc,by omega,
    by linarith only [S.total,hD],by omega⟩

theorem Weird.near_divisor {k p q : ℕ} (hw : Weird (2^k*p*q))
    (hk : 1 ≤ k) (hp : Nat.Prime p) (hq : Nat.Prime q) (hp' : 2 < p) (h : p < q)
    (ha : q ≤ excess (2^k*p*q)) (ht : 32 ≤ T) (hm : T^3 = (2:K)^(k+1))
    (hb : envelope T ≤ (excess (2^k*p*q) : K)) :
    ∃ L b : ℤ, T-2 < L ∧ (L:K) < T+2 ∧ 0 ≤ b ∧ b ≤ 5 ∧
      L ∣ ((2:ℤ)^(k+1)-1+b) := by
  let M := (2:ℤ)^(k+1)-1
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
  have hM : (M:K) = T^3-1 := by unfold M; push_cast; rw [hm]
  have hab : envelope T ≤ (a:K) := by unfold a; push_cast; exact hb
  have hn := S.near ht hM hab
  refine ⟨L,L-v+1-c,hn.left,hn.right,hn.small,hn.middle.trans hn.large,
    (p:ℤ)-M+(a/q+1),?_⟩
  change M+(L-v+1-c) = _
  linear_combination S.total

end Iannucci

#print axioms Iannucci.Strip.negative_square
#print axioms Iannucci.Strip.small_coefficient
#print axioms Iannucci.Strip.near
#print axioms Iannucci.Weird.near_divisor
