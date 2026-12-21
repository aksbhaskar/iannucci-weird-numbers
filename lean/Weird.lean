import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum



open Finset
namespace Iannucci
/-- The usual abundance, the excess of the divisor sum over twice the integer. -/
def excess (n : ℕ) := (∑ d ∈ n.divisors, d) - 2*n

/-- No subset of the distinct proper divisors has sum n. -/
def Weird (n : ℕ) : Prop :=
  n < ∑ d ∈ n.properDivisors, d ∧
  ∀ S : Finset ℕ, S ⊆ n.properDivisors → ∑ d ∈ S, d ≠ n

variable {m p q a b n k : ℕ}

lemma add_prime (hp : Nat.Prime p) (hm : 0<m) :
    (m*p).divisors=m.divisors ∪ m.divisors.image (p*·) := by
  ext d
  rw [Nat.mem_divisors,mem_union,Nat.mem_divisors,mem_image]
  have h := hp.pos
  constructor
  · rintro ⟨hd,_⟩
    by_cases ht : p∣d
    · obtain ⟨e,rfl⟩ := ht
      rw [mul_comm m p] at hd
      exact Or.inr ⟨e,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left h hd,hm.ne'⟩,rfl⟩
    · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr ht).symm.dvd_of_dvd_mul_right hd,hm.ne'⟩
  · refine fun g => ⟨?_,by positivity⟩
    rcases g with ⟨hd,_⟩|⟨w,hw,rfl⟩
    · exact dvd_mul_of_dvd_left hd _
    · rw [mul_comm m p]
      exact Nat.mul_dvd_mul (dvd_refl p) (Nat.mem_divisors.mp hw).1

lemma prime_disjoint (hc : ¬p∣m) :
    Disjoint m.divisors (m.divisors.image (p*·)) := by
  apply Finset.disjoint_left.mpr
  intro d hd he
  obtain ⟨w,_,rfl⟩ := mem_image.mp he
  exact hc (dvd_trans (dvd_mul_right _ _) (Nat.mem_divisors.mp hd).1)

lemma scale (p : ℕ) (s : Finset ℕ) : (∑ i ∈ s, p*i) = p*(∑ i ∈ s, i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [sum_insert h,sum_insert h,ih,mul_add]

lemma prime_sum (hp : Nat.Prime p) (hm : 0<m) (hc : ¬p∣m) :
    ∑ d ∈ (m*p).divisors, d=(∑ d ∈ m.divisors, d)*(p+1) := by
  rw [add_prime hp hm,sum_union (prime_disjoint hc),
    sum_image (by intro i _ j _ h;exact Nat.mul_left_cancel hp.pos h),scale]
  ring

lemma power_sum (k : ℕ) : ∑ d ∈ (2^k : ℕ).divisors, d=2^(k+1)-1 := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ,ih,pow_succ 2 (k+1)]
    have : 0 < (2:ℕ)^(k+1) := by positivity
    omega

end Iannucci


open Finset
namespace Iannucci
variable {m p q a b n k : ℕ}

def Represent (n a : ℕ) := ∃ s : Finset ℕ, s ⊆ n.divisors ∧ ∑ i ∈ s, i=a

lemma binary {a k : ℕ} (h : a < 2^(k+1)) : Represent (2^k) a := by
  induction k generalizing a with
  | zero =>
    norm_num at h
    interval_cases a
    · exact ⟨∅,empty_subset _,by simp⟩
    · exact ⟨{1},by simp,by simp⟩
  | succ k ih =>
    have hn : (2:ℕ)^(k+1)≠0 := by positivity
    have hpow : 2^k∣(2:ℕ)^(k+1) := pow_dvd_pow _ (by omega)
    have hs : (2^k:ℕ).divisors ⊆ (2^(k+1):ℕ).divisors := fun _ e =>
      Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp e).1 hpow,hn⟩
    by_cases d : a<2^(k+1)
    · obtain ⟨s,g,e⟩ := ih d
      exact ⟨s,Subset.trans g hs,e⟩
    rw [pow_succ 2 (k+1)] at h
    obtain ⟨s,g,e⟩ := ih (show a-2^(k+1)<2^(k+1) by omega)
    have hself : 2^(k+1)∈(2^(k+1):ℕ).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hn⟩
    have absent : 2^(k+1)∉s := by
      intro t
      have hh := Nat.le_of_dvd (show 0<(2:ℕ)^k by positivity) (Nat.mem_divisors.mp (g t)).1
      rw [pow_succ] at hh
      have hh' : 0<(2:ℕ)^k := by positivity
      omega
    exact ⟨insert (2^(k+1)) s,insert_subset hself (Subset.trans g hs),
      by rw [sum_insert absent,e];omega⟩

lemma pair_sets (hp : Nat.Prime p) (hm : 0<m) (hc : ¬p∣m)
    {s t : Finset ℕ} (hs : s ⊆ m.divisors) (ht : t ⊆ m.divisors) :
    (s ∪ t.image (p*·)) ⊆ (m*p).divisors ∧
    (∑ d ∈ s ∪ t.image (p*·), d)=(∑ d ∈ s, d)+p*(∑ d ∈ t, d) := by
  rw [add_prime hp hm]
  have h' : t.image (p*·) ⊆ m.divisors.image (p*·) := image_mono _ ht
  refine ⟨union_subset_union hs h',?_⟩
  rw [sum_union (Disjoint.mono hs h' (prime_disjoint hc)),
    sum_image (by intro i _ j _ h;exact Nat.mul_left_cancel hp.pos h),scale]

end Iannucci


open Finset
namespace Iannucci
variable {m p q a b n k i j r : ℕ}

lemma nodiv (hp : Nat.Prime p) (hq : Nat.Prime q) (hp' : 2<p) (h : p<q) (k : ℕ) :
    ¬p∣2^k ∧ ¬q∣2^k*p := by
  constructor
  · intro e
    have := Nat.le_of_dvd (show 0<2 by omega) (hp.dvd_of_dvd_pow e)
    omega
  · intro e
    rcases hq.dvd_mul.mp e with f|f
    · have := Nat.le_of_dvd (show 0<2 by omega) (hq.dvd_of_dvd_pow f)
      omega
    · have := Nat.le_of_dvd hp.pos f
      omega

lemma triple (hp : Nat.Prime p) (hq : Nat.Prime q) (hp' : 2<p) (h : p<q)
    (hi : i<2^(k+1)) (hj : j<2^(k+1)) (hr : r<2^(k+1)) :
    ∃ S : Finset ℕ, S ⊆ (2^k*p*q).properDivisors ∧ ∑ d ∈ S, d=i*p+j*q+r := by
  obtain ⟨hc,hd⟩ := nodiv hp hq hp' h k
  have hm : 0<(2:ℕ)^k := by positivity
  have he : 0<2^k*p := mul_pos hm hp.pos
  obtain ⟨T,hT,eT⟩ := binary hr
  obtain ⟨U,hU,eU⟩ := binary hi
  obtain ⟨V,hV,eV⟩ := binary hj
  have hV' : V ⊆ (2^k*p).divisors := by
    rw [add_prime hp hm]
    exact Subset.trans hV subset_union_left
  obtain ⟨hB,eB⟩ := pair_sets hp hm hc hT hU
  obtain ⟨hS,eS⟩ := pair_sets hq he hd hB hV'
  refine ⟨_,?_,eS.trans (by rw [eB,eT,eU,eV];ring)⟩
  intro d H
  refine Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hS H)).1,?_⟩
  rcases mem_union.mp H with H|H
  · exact (Nat.le_of_dvd he (Nat.mem_divisors.mp (hB H)).1).trans_lt
      (lt_mul_of_one_lt_right he hq.one_lt)
  obtain ⟨w,hw,rfl⟩ := mem_image.mp H
  rw [mul_comm q]
  exact Nat.mul_lt_mul_of_pos_right ((Nat.le_of_dvd hm (Nat.mem_divisors.mp (hV hw)).1).trans_lt
    (lt_mul_of_one_lt_right hm hp.one_lt)) hq.pos

end Iannucci


open Finset
namespace Iannucci
variable {m p q a b n k i j r : ℕ}

lemma Weird.abundant (hw : Weird n) :
    0<excess n ∧ excess n+2*n=∑ d ∈ n.divisors, d := by
  unfold excess
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have := hw.1
  omega

lemma Weird.reject (hw : Weird n) {S : Finset ℕ} (hS : S ⊆ n.properDivisors) :
    excess n ≠ ∑ d ∈ S, d := by
  intro h
  apply hw.2 (n.properDivisors \ S) sdiff_subset
  have e := hw.abundant.2
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at e
  have := sum_sdiff (f := id) hS
  simp only [id] at this
  omega

lemma Weird.avoid (hw : Weird (2^k*p*q)) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp' : 2<p) (h : p<q) :
    ∀ i j r : ℤ, 0≤i → i≤(2:ℤ)^(k+1)-1 → 0≤j → j≤(2:ℤ)^(k+1)-1 →
      0≤r → r≤(2:ℤ)^(k+1)-1 → (excess (2^k*p*q):ℤ)≠i*p+j*q+r := by
  intro i j r i0 hi j0 hj r0 hr
  have ht (z : ℤ) (hz : 0≤z) (ht : z≤(2:ℤ)^(k+1)-1) : z.toNat < 2^(k+1) := by
    have h1 : (z.toNat:ℤ)<(2:ℤ)^(k+1) := by omega
    exact_mod_cast h1
  obtain ⟨S,hS,e⟩ := triple hp hq hp' h (ht i i0 hi) (ht j j0 hj) (ht r r0 hr)
  have hf := hw.reject hS
  rw [e] at hf
  have ht' : (excess (2^k*p*q):ℤ) ≠ (i.toNat:ℤ)*p+(j.toNat:ℤ)*q+r.toNat := by
    exact_mod_cast hf
  rwa [Int.toNat_of_nonneg i0,Int.toNat_of_nonneg j0,Int.toNat_of_nonneg r0] at ht'

end Iannucci


open Finset
namespace Iannucci
variable {m p q a b n k i j r : ℕ}

lemma Weird.formula (hw : Weird (2^k*p*q)) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp' : 2<p) (h : p<q) :
    (excess (2^k*p*q):ℤ)+((p:ℤ)-((2:ℤ)^(k+1)-1))*q=((2:ℤ)^(k+1)-1)*(p+1) := by
  obtain ⟨hc,hd⟩ := nodiv hp hq hp' h k
  have hm : 0<(2:ℕ)^k := by positivity
  have he := hw.abundant.2
  rw [prime_sum hq (mul_pos hm hp.pos) hd,prime_sum hp hm hc,power_sum] at he
  have hz := congrArg (Nat.cast : ℕ → ℤ) he
  have ht : 1≤(2:ℕ)^(k+1) := Nat.one_le_of_lt (by positivity)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ht] at hz
  push_cast at hz
  rw [pow_succ 2 k] at hz ⊢
  linear_combination hz

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J : ℤ}

structure Gap (M p q a x J : ℤ) : Prop where
  base : 3 ≤ M
  sum : p=M+x
  size : 2 ≤ x
  small : x<M
  even : x%2=0
  odd : M%2=1
  larger : p<q
  prime_odd : q%2=1
  excess : a+x*q=M*(p+1)
  positive : 0<a
  low : J*q≤a
  high : a<(J+1)*q
  avoids : ∀ i j r : ℤ, 0≤i → i≤M → 0≤j → j≤M → 0≤r → r≤M →
    a≠i*p+j*q+r

lemma Gap.jrange (G : Gap M p q a x J) : 0≤J ∧ x+J≤M := by
  obtain ⟨b,s,h,_,_,_,l,_,e,t,g,w,_⟩ := G
  have hj : 0≤J := by
    by_contra! f
    have d := mul_nonpos_of_nonpos_of_nonneg (show J+1≤0 by omega) (show 0≤q by omega)
    omega
  exact ⟨hj,by nlinarith [mul_le_mul_of_nonneg_left (show p+1≤q by omega) (show 0≤x+J by omega)]⟩

lemma Gap.residue (G : Gap M p q a x J) {j : ℤ} (hj : 0≤j) (hJ : j≤J) :
    ∃ k t : ℤ, 0<t ∧ t<x ∧ a-j*q=k*p-t := by
  obtain ⟨_,d⟩ := G.jrange
  obtain ⟨b,s,h,sm,_,_,l,_,e,_,g,_,f⟩ := G
  let z := a-j*q
  have hn : 0≤z := sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hJ (by omega : 0≤q)).trans g)
  have hp : 0<p := by omega
  have hi : z/p < M+1 := by
    apply (Int.ediv_lt_iff_lt_mul hp).mpr
    unfold z
    nlinarith
  have hr := Int.emod_nonneg z (by omega : p≠0)
  have hs := Int.emod_lt_of_pos z hp
  have hz := Int.mul_ediv_add_emod z p
  have hr' : M<z%p := by
    by_contra! hb
    apply f (z/p) j (z%p) (Int.ediv_nonneg hn hp.le) (by omega) hj (by omega) hr hb
    unfold z at *
    nlinarith
  refine ⟨z/p+1,p-z%p,by omega,by omega,?_⟩
  change z=_
  nlinarith

lemma cancel_small {u : ℤ} (hp : 0<p) (lo : -p<u*p) (hi : u*p<p) : u=0 := by
  rcases lt_trichotomy u 0 with h|h|h
  · nlinarith [show u≤ -1 by omega]
  · exact h
  · nlinarith [show 1≤u by omega]

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c : ℤ}

lemma to_gap (hm : 3≤M) (ho : M%2=1) (hp : 2<p)
    (hp' : p%2=1) (hq : p<q) (hq' : q%2=1)
    (ha : 0<a) (he : a+(p-M)*q=M*(p+1))
    (hf : ∀ i j r : ℤ, 0≤i → i≤M → 0≤j → j≤M → 0≤r → r≤M → a≠i*p+j*q+r) :
    M<a ∧ Gap M p q a (p-M) (a/q) := by
  have h1 : M<a := by
    by_contra! h
    exact hf 0 0 a le_rfl (by omega) le_rfl (by omega) ha.le h (by ring)
  have h2 : M<p := by
    by_contra! h
    exact hf M (M-p) M (by omega) le_rfl (by omega) (by omega) (by omega) le_rfl
      (by linear_combination he)
  have h3 : p-M<M := by
    by_contra! h
    nlinarith only [h1, he, mul_le_mul_of_nonneg_right h (show 0≤q by omega),
      mul_le_mul_of_nonneg_left hq.le (show 0≤M by omega)]
  exact ⟨h1,hm,by omega,by omega,h3,by omega,ho,hq,hq',he,ha,
    Int.ediv_mul_le _ (by omega),Int.lt_ediv_add_one_mul_self _ (by omega),hf⟩

end Iannucci


open Finset
namespace Iannucci
variable {m p q a b n k i j r : ℕ}

lemma Weird.lift (hw : Weird (2^k*p*q)) (hk : 1≤k) (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hp' : 2<p) (h : p<q) :
    let M : ℤ := 2^(k+1)-1
    let a : ℤ := excess (2^k*p*q)
    M<a ∧ Gap M p q a (p-M) (a/q) := by
  have ht : 2≤(2:ℤ)^k := by
    have hh : (2:ℕ)^1≤(2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
    simpa using (show (2:ℤ)^1≤(2:ℤ)^k by exact_mod_cast hh)
  have hp2 := hp.eq_two_or_odd.resolve_left (by omega)
  have hq2 := hq.eq_two_or_odd.resolve_left (by omega)
  have ha := hw.abundant.1
  exact to_gap (by rw [pow_succ];omega) (by rw [pow_succ];omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (hw.formula hp hq hp' h) (hw.avoid hp hq hp' h)

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J : ℤ}

/-- The positive distances to the next multiple of p form a progression. -/
lemma Gap.progression (G : Gap M p q a x J) (hj : 1≤J) :
    ∃ t u L c : ℤ, 0<t ∧ t<x ∧ q=L*p+u ∧ t=(u+1)*x-c*p ∧
      0<t+J*u ∧ t+J*u<x := by
  obtain ⟨k,t,h0,ht,e⟩ := G.residue (j := 0) le_rfl (by omega)
  obtain ⟨k',t',h1,ht',e'⟩ := G.residue (j := 1) (by omega) hj
  let u := t'-t
  let L := k-k'
  have hq : q=L*p+u := by unfold L u;linarith
  have hs := G.sum
  have he := G.excess
  have hb := G.small
  have hh : 0<p := by omega
  have id : t=(u+1)*x-(M+1-L*x-k)*p := by
    linear_combination -he+e+hs+x*hq
  have step (j : ℕ) (h : (j:ℤ)≤J) : 0<t+j*u ∧ t+j*u<x := by
    induction j with
    | zero => simpa using And.intro h0 ht
    | succ j ih =>
      obtain ⟨l,r,hr,hr',hr''⟩ := G.residue (j := j+1) (by omega) (by omega)
      obtain ⟨hd,hf⟩ := ih (by omega)
      have hu : -x<u ∧ u<x := by unfold u;omega
      have hx : (k-((j:ℤ)+1)*L-l)*p = t+(j+1:ℤ)*u-r := by
        linear_combination hr''-e+((j:ℤ)+1)*hq
      have z := cancel_small (u := k-((j:ℤ)+1)*L-l) hh
        (by rw [hx];linarith) (by rw [hx];linarith)
      rw [z,zero_mul] at hx
      push_cast
      constructor <;> linarith
  have h := step J.toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega)] at h
  exact ⟨t,u,L,M+1-L*x-k,h0,ht,hq,id,h⟩

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c : ℤ}

lemma Gap.ratio (G : Gap M p q a x J) (ha : M*(M+3)≤3*a) :
    (x-2*J-2)*M<3*J*x ∧ 1≤J ∧ x<5*J+2 := by
  obtain ⟨hj,_⟩ := G.jrange
  have hx := G.size
  have hb := G.base
  have hm := G.small
  have h : a*(x+J+1)<M*(p+1)*(J+1) := by
    have h1 := mul_lt_mul_of_pos_left G.high (show 0<x by omega)
    have h2 := congrArg (· * (J+1)) G.excess
    nlinarith only [h1,h2]
  have hh : (M+3)*(x+J+1)<3*(p+1)*(J+1) := by
    apply lt_of_mul_lt_mul_left _ (show 0≤M by omega)
    nlinarith only [h,mul_le_mul_of_nonneg_right ha (show 0≤x+J+1 by omega)]
  rw [G.sum] at hh
  have h1 : (x-2*J-2)*M<3*J*x := by linarith
  refine ⟨h1,?_,?_⟩
  · by_contra! hf
    have : J=0 := by omega
    rw [this] at h1
    nlinarith
  · by_contra! hf
    nlinarith [mul_le_mul_of_nonneg_left hm.le hj]

lemma Gap.bound_q (G : Gap M p q a x J) (hj : 1≤J) :
    (x+1)*q≤M*(p+1) := by
  have hp := G.sum
  have hx := G.size
  have hb := G.base
  have hq := G.larger
  nlinarith only [G.excess,G.low,mul_le_mul_of_nonneg_right hj (show 0≤q by omega)]

lemma Gap.short_q (G : Gap M p q a x J) (hj : 1≤J)
    {r d : ℤ} (hr : 0<r) (hd : 0<d) (h : r*M≤d*x) : r*q<d*p := by
  have hp := G.sum
  have hx := G.size
  have hb := G.base
  apply lt_of_mul_lt_mul_left _ (show 0≤x+1 by omega)
  nlinarith only [mul_le_mul_of_nonneg_left (G.bound_q hj) hr.le,
    mul_le_mul_of_nonneg_right h (show 0≤p+1 by omega),mul_lt_mul_of_pos_left (show x<p by omega) hd]

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c : ℤ}

lemma pin {b m : ℤ} (hp : 0<p) (lo : (m-1)*p<b*p) (hi : b*p<(m+1)*p) : b=m := by
  have := lt_of_mul_lt_mul_right lo hp.le
  have := lt_of_mul_lt_mul_right hi hp.le
  omega

lemma Gap.restrict (G : Gap M p q a x J) (hj : 1≤J) (hx : x<5*J+2)
    (h0 : 0<t) (ht : t<x) (e : t=(u+1)*x-c*p)
    (l : 0<t+J*u) (h : t+J*u<x) : u= -4 ∨ u= -3 ∨ u=2 ∨ u=3 ∨ u=4 := by
  have hm := G.sum
  have hs := G.small
  have hp : 0<p := by omega
  have hl : -4≤u := by
    by_contra! hf
    have hh := mul_le_mul_of_nonneg_left (show u≤ -5 by omega) (show 0≤J by omega)
    omega
  have hu : u≤4 := by
    by_contra! hf
    have hh := mul_le_mul_of_nonneg_left (show 5≤u by omega) (show 0≤J by omega)
    omega
  by_cases ha : -2≤u ∧ u≤1
  · have he := mul_le_mul_of_nonneg_right (show -1≤u+1 by omega) (show 0≤x by omega)
    have hf := mul_le_mul_of_nonneg_right (show u+1≤2 by omega) (show 0≤x by omega)
    have hc := cancel_small (u:=c) hp (by linarith) (by linarith)
    rw [hc,zero_mul,sub_zero] at e
    rcases le_or_gt (u+1) 0 with f|f
    · have := mul_nonpos_of_nonpos_of_nonneg f (show 0≤x by omega)
      omega
    · have h' := mul_le_mul_of_nonneg_right (show 1≤u+1 by omega) (show 0≤x by omega)
      omega
  omega

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c : ℤ}

lemma Gap.no_two (G : Gap M p q a x J) (hj : 1≤J)
    (h0 : 0<t) (e : t=3*x-c*p) (h : t+J*2<x)
    (f : q=L*p+2) : False := by
  have hm := G.sum
  have hs := G.small
  have hq := G.larger
  have hp : 0<p := by omega
  have hc := pin (b:=c) (m:=1) hp (by linarith) (by linarith)
  rw [hc] at e
  have h1 := G.short_q hj (d:=2) (r:=1) (by decide) (by decide) (by omega)
  have hL := pin (b:=L) (m:=1) hp (by linarith) (by linarith)
  rw [hL] at f
  have h2 : a=(M-x)*q-M := by linear_combination G.excess-M*f
  have h3 := mul_le_mul_of_nonneg_right (show J+1≤M-x-1 by omega) (show 0≤q by omega)
  linarith [G.high]

lemma Gap.no_neg_three (G : Gap M p q a x J) (hj : 1≤J)
    (h0 : 0<t) (ht : t<x) (e : t= -2*x-c*p)
    (f : q=L*p-3) : False := by
  have hm := G.sum
  have hs := G.small
  have hq := G.larger
  have hp : 0<p := by omega
  have hc := pin (b:=c) (m:= -1) hp (by linarith) (by linarith)
  rw [hc] at e
  have hL : 1<L := lt_of_mul_lt_mul_right (by linarith : 1*p<L*p) hp.le
  have h1 := mul_le_mul_of_nonneg_right (show 2≤L by omega) hp.le
  have h2 := mul_le_mul_of_nonneg_left (show 2*p-3≤q by omega) (show 0≤x+1 by omega)
  have h3 := mul_le_mul_of_nonneg_right (show M≤2*x-1 by omega) (show 0≤p+1 by omega)
  linarith [G.bound_q hj]

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c : ℤ}

lemma Gap.no_three (G : Gap M p q a x J) (hj : 1≤J)
    (h0 : 0<t) (e : t=4*x-c*p)
    (h : t+J*3<x) (f : q=L*p+3) : False := by
  have hm := G.sum
  have hs := G.small
  have hq := G.larger
  have hp : 0<p := by omega
  have hc := pin (b:=c) (m:=1) hp (by linarith) (by linarith)
  rw [hc] at e
  have h1 := G.short_q hj (d:=3) (r:=1) (by decide) (by decide) (by omega)
  have ho := G.odd
  have hx := G.even
  have hq' := G.prime_odd
  have h2 : 0<L := lt_of_mul_lt_mul_right (by linarith : 0*p<L*p) hp.le
  have h3 : L<3 := lt_of_mul_lt_mul_right (by linarith : L*p<3*p) hp.le
  have hL : L=2 := by
    interval_cases L
    · omega
    · rfl
  rw [hL] at f
  have h4 : a=(M-2*x)*p-t := by linear_combination G.excess-x*f+e-hm
  have h5 := mul_le_mul_of_nonneg_right (show 2*(J+1)+1≤M-2*x by omega) hp.le
  have h6 : a<(J+1)*(2*p+3) := by rw [← f];exact G.high
  linarith

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c : ℤ}

lemma Gap.no_four (G : Gap M p q a x J) (hj : 1≤J) (hx : x<5*J+2)
    (hr : (x-2*J-2)*M<3*J*x) (h0 : 0<t) (ht : t<x)
    (e : t=(u+1)*x-c*p) (f : q=L*p+u)
    (l : 0<t+J*u) (h : t+J*u<x) (hu : u= -4 ∨ u=4) : False := by
  have hm := G.sum
  have hs := G.small
  have hq := G.larger
  have hp : 0<p := by omega
  have h1 : 4*J+2≤x := by rcases hu with rfl|rfl <;> omega
  have h2 : 2*M<3*x := by
    apply lt_of_mul_lt_mul_left _ (show 0≤J by omega)
    nlinarith only [hr,mul_le_mul_of_nonneg_right (show 2*J≤x-2*J-2 by omega)
      (show 0≤M by omega)]
  have h3 := G.short_q hj (r:=2) (d:=3) (by decide) (by decide) h2.le
  have hL := pin (b:=L) (m:=1) hp (by omega) (by omega)
  rw [hL] at f
  have hu' : u=4 := by omega
  subst u
  have hc := pin (b:=c) (m:=2) hp (by linarith) (by linarith)
  rw [hc] at e
  have h4 : a=(M-x)*q-3*M := by linear_combination G.excess-M*f
  have h5 : M-x≤J+2 := by
    by_contra! g
    have := mul_le_mul_of_nonneg_right (show J+1≤M-x-2 by omega) (show 0≤q by omega)
    linarith [G.high]
  omega

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c : ℤ}

/-- The arithmetic part of the theorem does not need primality. -/
theorem Gap.upper (G : Gap M p q a x J) : 3*a<M*(M+3) := by
  by_contra! ha
  obtain ⟨hr,hj,hx⟩ := G.ratio ha
  obtain ⟨t,u,L,c,h0,ht,f,e,l,h⟩ := G.progression hj
  rcases G.restrict hj hx h0 ht e l h with hu|hu|hu|hu|hu
  · exact G.no_four hj hx hr h0 ht e f l h (.inl hu)
  · subst u
    exact G.no_neg_three (c:=c) (L:=L) hj h0 ht (by linarith) (by linarith)
  · subst u
    exact G.no_two (c:=c) hj h0 (by linarith) h f
  · subst u
    exact G.no_three (c:=c) hj h0 (by linarith) h f
  · exact G.no_four hj hx hr h0 ht e f l h (.inr hu)

end Iannucci


open Finset
namespace Iannucci
variable {m p q a b n k i j r : ℕ}

/-- Strict cross-multiplied bound in terms of Iannucci's excess. -/
theorem bound (hk : 1≤k) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp' : 2<p) (h : p<q) (hw : Weird (2^k*p*q)) :
    let M : ℤ := 2^(k+1)-1
    let a : ℤ := excess (2^k*p*q)
    M<a ∧ 3*a<M*(M+3) := by
  obtain ⟨lo,g⟩ := hw.lift hk hp hq hp' h
  exact ⟨lo,g.upper⟩

/-- Iannucci (2015), conjecture (6), directly in terms of distinct proper
divisors, with integer subtraction and no rounding of the right side. -/
theorem conjecture_six (hk : 1≤k) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp' : 2<p) (h : p<q)
    (ha : 2^k*p*q < ∑ d ∈ (2^k*p*q).properDivisors, d)
    (hf : ∀ S : Finset ℕ, S ⊆ (2^k*p*q).properDivisors → ∑ d ∈ S, d ≠ 2^k*p*q) :
    let n : ℕ := 2^k*p*q
    let M : ℤ := 2^(k+1)-1
    let a : ℤ := (∑ d ∈ n.divisors, (d:ℤ))-2*n
    M<a ∧ 3*a<(M+1)*(M+2) := by
  have hw : Weird (2^k*p*q) := ⟨ha,hf⟩
  have he : (excess (2^k*p*q):ℤ)+2*(↑(2^k*p*q : ℕ):ℤ) =
      ∑ d ∈ (2^k*p*q).divisors, (d:ℤ) := by
    have gs (s : Finset ℕ) : (↑(∑ d ∈ s, d):ℤ)=∑ d ∈ s, (d:ℤ) :=
      map_sum (Nat.castRingHom ℤ) (fun d : ℕ => d) s
    rw [← gs]
    exact_mod_cast hw.abundant.2
  obtain ⟨lo,hi⟩ := bound hk hp hq hp' h hw
  dsimp only
  constructor
  · omega
  · linarith only [he,hi]

end Iannucci


#print axioms Iannucci.prime_sum
#print axioms Iannucci.power_sum
#print axioms Iannucci.binary
#print axioms Iannucci.triple
#print axioms Iannucci.Weird.reject
#print axioms Iannucci.Weird.avoid
#print axioms Iannucci.Weird.formula
#print axioms Iannucci.Gap.residue
#print axioms Iannucci.Gap.progression
#print axioms Iannucci.Gap.ratio
#print axioms Iannucci.Gap.restrict
#print axioms Iannucci.Gap.no_two
#print axioms Iannucci.Gap.no_neg_three
#print axioms Iannucci.Gap.no_three
#print axioms Iannucci.Gap.no_four
#print axioms Iannucci.Gap.upper
#print axioms Iannucci.to_gap
#print axioms Iannucci.Weird.lift
#print axioms Iannucci.bound
#print axioms Iannucci.conjecture_six
