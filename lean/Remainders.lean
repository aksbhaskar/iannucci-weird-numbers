import Weird


open Finset
namespace Iannucci
variable {m p q a b n k i j r : ℕ}

lemma split (hp : Nat.Prime p) (hm : 0<m) (hc : ¬p∣m)
    {S : Finset ℕ} (hS : S ⊆ (m*p).divisors) :
    ∃ T U : Finset ℕ, T ⊆ m.divisors ∧ U ⊆ m.divisors ∧
      (∑ d ∈ S, d)=(∑ d ∈ T, d)+p*(∑ d ∈ U, d) := by
  let T := S ∩ m.divisors
  let U := m.divisors.filter (fun d => p*d∈S)
  have hT : T ⊆ m.divisors := inter_subset_right
  have hU : U ⊆ m.divisors := filter_subset _ _
  have e : S=T ∪ U.image (p*·) := by
    ext d
    rw [mem_union,mem_image]
    constructor
    · intro hd
      have h := hS hd
      rw [add_prime hp hm] at h
      rcases mem_union.mp h with g|g
      · exact .inl (mem_inter.mpr ⟨hd,g⟩)
      · obtain ⟨w,hw,rfl⟩ := mem_image.mp g
        exact .inr ⟨w,mem_filter.mpr ⟨hw,hd⟩,rfl⟩
    · rintro (h|⟨w,hw,rfl⟩)
      · exact (mem_inter.mp h).1
      · exact (mem_filter.mp hw).2
  exact ⟨T,U,hT,hU,e ▸ (pair_sets hp hm hc hT hU).2⟩

end Iannucci


open Finset
namespace Iannucci
variable {m p q a b n k i j r : ℕ}

lemma sum_binary {S : Finset ℕ} (hS : S ⊆ (2^k:ℕ).divisors) :
    (∑ d ∈ S, d)≤2^(k+1)-1 := by
  rw [← power_sum]
  exact sum_le_sum_of_subset hS

lemma parts (hp : Nat.Prime p) (hq : Nat.Prime q) (hp' : 2<p) (h : p<q)
    {S : Finset ℕ} (hS : S ⊆ (2^k*p*q).properDivisors) (h1 : ∑ d ∈ S, d < p*q) :
    ∃ i j r : ℕ, i≤2^(k+1)-1 ∧ j≤2^(k+1)-1 ∧ r≤2^(k+1)-1 ∧
      (∑ d ∈ S, d)=i*p+j*q+r := by
  have hm : 0<(2:ℕ)^k := by positivity
  obtain ⟨hc,hd⟩ := nodiv hp hq hp' h k
  obtain ⟨T,U,hT,hU,e⟩ := split hq (mul_pos hm hp.pos) hd
    (Subset.trans hS Nat.properDivisors_subset_divisors)
  obtain ⟨V,W,hV,hW,f⟩ := split hp hm hc hT
  obtain ⟨Y,Z,hY,_,g⟩ := split hp hm hc hU
  have hz : (∑ d ∈ Z, d)=0 := by
    by_contra! hh
    have h2 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hh)
    have h3 := Nat.mul_le_mul_left q ((show p≤∑ d ∈ U, d by omega))
    rw [mul_comm p] at h1
    omega
  refine ⟨_,_,_,sum_binary hW,sum_binary hY,sum_binary hV,?_⟩
  rw [e,f,g,hz]
  ring

end Iannucci


open Finset
namespace Iannucci
variable {m p q a b n k i j r : ℕ}

lemma weird_of_avoid (hp : Nat.Prime p) (hq : Nat.Prime q) (hp' : 2<p) (h : p<q)
    (e : (∑ d ∈ (2^k*p*q).divisors, d)=a+2*(2^k*p*q)) (ha : 0<a) (has : a<p*q)
    (hf : ∀ i j r : ℕ, i≤2^(k+1)-1 → j≤2^(k+1)-1 → r≤2^(k+1)-1 → a≠i*p+j*q+r) :
    Weird (2^k*p*q) := by
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at e
  refine ⟨by omega,?_⟩
  intro S hS e'
  have he := sum_sdiff (f:=id) hS
  simp only [id] at he
  have hs : ∑ d ∈ ((2^k*p*q).properDivisors \ S), d=a := by omega
  obtain ⟨i,j,r,hi,hj,hr,f⟩ := parts hp hq hp' h sdiff_subset (hs.trans_lt has)
  exact hf i j r hi hj hr (hs.symm.trans f)

lemma avoid_of_test {M p q a : ℕ} (hp : M<p) (hq : 0<q)
    (ht : ∀ j : ℕ, j≤a/q → M<(a-j*q)%p) (i j r : ℕ) (hr : r≤M) :
    a ≠ i*p+j*q+r := by
  intro e
  have h1 : j≤a/q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have h2 := ht j h1
  rw [show a-j*q=r+i*p by omega,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (hr.trans_lt hp)] at h2
  omega

end Iannucci


open Finset
namespace Iannucci
variable {m p q a b n k i j r : ℕ}

lemma at_most (hp : Nat.Prime p) (hq : Nat.Prime q) (hp' : 2<p) (h : p<q)
    (hm : 2^(k+1)-1<p)
    (e : (∑ d ∈ (2^k*p*q).divisors, d)=a+2*(2^k*p*q)) :
    a<(2^(k+1)-1)*p := by
  obtain ⟨hc,hd⟩ := nodiv hp hq hp' h k
  have hb : 0<(2:ℕ)^k := by positivity
  rw [prime_sum hq (mul_pos hb hp.pos) hd,prime_sum hp hb hc,power_sum] at e
  let M := 2^(k+1)-1
  change M<p at hm
  have h1 : M+1=2*2^k := by unfold M;rw [pow_succ];omega
  have h2 : M*(p+1)*(q+1)=a+(M+1)*(p*q) := by rw [h1,e];ring
  have h3 := Nat.mul_le_mul_right q (show M+1≤p by omega)
  change a<M*p
  nlinarith only [h2,h3,show M<q by omega]

/-- A complete test using the remainders of the excess. -/
theorem exact_test (hp : Nat.Prime p) (hq : Nat.Prime q) (hp' : 2<p) (h : p<q)
    (hm : 2^(k+1)-1<p) (ha : 0<a)
    (e : (∑ d ∈ (2^k*p*q).divisors, d)=a+2*(2^k*p*q)) :
    Weird (2^k*p*q) ↔ ∀ j : ℕ, j≤a/q → 2^(k+1)-1<(a-j*q)%p := by
  have hb := at_most hp hq hp' h hm e
  constructor
  · intro hw j hj
    have hx : excess (2^k*p*q)=a := by unfold excess;omega
    by_contra! hr
    let i := (a-j*q)/p
    have h1 : i<2^(k+1)-1 :=
      (Nat.div_lt_iff_lt_mul hp.pos).mpr (lt_of_le_of_lt (Nat.sub_le _ _) hb)
    have h2 : j*q≤a := (Nat.le_div_iff_mul_le hq.pos).mp hj
    have h3 : j<2^(k+1)-1 :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.mul_le_mul_left j h.le)
        (h2.trans_lt hb)) (Nat.zero_le _)
    obtain ⟨S,hS,hs⟩ := triple hp hq hp' h (i:=i) (j:=j) (r:=(a-j*q)%p) (k:=k)
      (by omega) (by omega) (by omega)
    apply hw.reject hS
    rw [hx,hs, mul_comm i]
    have he := Nat.div_add_mod (a-j*q) p
    unfold i
    omega
  · intro ht
    have has : a<p*q := by nlinarith [Nat.mul_le_mul_right p (hm.le.trans h.le)]
    exact weird_of_avoid hp hq hp' h e ha has fun i j r _ _ hr => avoid_of_test hm hq.pos ht i j r hr

end Iannucci


#print axioms Iannucci.split
#print axioms Iannucci.sum_binary
#print axioms Iannucci.parts
#print axioms Iannucci.weird_of_avoid
#print axioms Iannucci.avoid_of_test
#print axioms Iannucci.at_most
#print axioms Iannucci.exact_test
