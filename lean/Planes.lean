import Spacing

/-!
This module contains the rational-plane argument. The Subspace Theorem
itself is not used as an axiom. The last implication explicitly takes a
finite covering by planes as a hypothesis.
-/

namespace Iannucci

/-- The exponent is indexed by n = k + 1. -/
def Failure (n : ℕ) : Prop :=
  ∃ k p q : ℕ, n = k + 1 ∧ 1 ≤ k ∧ Nat.Prime p ∧ Nat.Prime q ∧ 2 < p ∧ p < q ∧
    Weird (2^k*p*q) ∧ q ≤ excess (2^k*p*q) ∧
    ((2:ℤ)^n-1)^5 ≤ (excess (2^k*p*q) : ℤ)^3

variable {n m l h j : ℕ} {r w s u v z x B C T c d : ℤ}

theorem Failure.candidate (H : Failure n) : ∃ r w, Candidate n r w := by
  obtain ⟨k,p,q,rfl,hk,hp,hq,hp',h,hw,ha,he⟩ := H
  rcases (hw.refinement hk hp hq hp' h ha).2 with ht | ht
  · exact False.elim ((not_lt_of_ge he) ht)
  · exact ⟨_,ht.candidate (Nat.succ_pos k)⟩

theorem Failure.gap (H : Failure n) (K : Failure m) (L : Failure l)
    (hnm : n < m) (hml : m < l) (e1 : n % 3 = m % 3) (e2 : m % 3 = l % 3) :
    3*n+3 < 2*l := by
  obtain ⟨_,_,H'⟩ := H.candidate
  obtain ⟨_,_,K'⟩ := K.candidate
  obtain ⟨_,_,L'⟩ := L.candidate
  exact Spacing.gap H' K' L' hnm hml e1 e2

/-- A rational plane through the origin after clearing denominators. -/
structure Plane where
  A : ℤ
  F : ℤ
  G : ℤ
  nz : A ≠ 0 ∨ F ≠ 0 ∨ G ≠ 0

def Plane.onPoint (P : Plane) (x r w : ℤ) : Prop :=
  P.A*x^2 + P.F*x*r + P.G*w = 0

def Plane.meets (P : Plane) (n : ℕ) : Prop :=
  ∃ r w, Candidate n r w ∧ P.onPoint (2^(n/3)) r w

lemma Plane.relation (P : Plane) (h1 : P.onPoint x r w)
    (h2 : P.onPoint (B*x) s u) (hs : s = B*r+c) :
    P.G*(B^2*w-u) = P.F*B*x*c := by
  unfold onPoint at *
  rw [hs] at h2
  linear_combination B^2*h1-h2

lemma Plane.last_nonzero (P : Plane) (h1 : P.onPoint x r w)
    (h2 : P.onPoint (B*x) s u) (hs : s = B*r+c) (xp : 0 < x)
    (bp : 0 < B) (cp : 0 < c) : P.G ≠ 0 := by
  have hh := P.relation h1 h2 hs
  intro he
  rw [he,zero_mul] at hh
  have hf : P.F = 0 := by
    have hh' : P.F * (B*x*c) = 0 := by linear_combination -hh
    exact (mul_eq_zero.mp hh').resolve_right (by positivity)
  unfold onPoint at h1
  rw [hf,he] at h1
  have hp : P.A*x^2 = 0 := by simpa using h1
  have hz := (mul_eq_zero.mp hp).resolve_right (by positivity)
  exact P.nz.elim (fun H => H hz) (fun h' => h'.elim (fun H => H hf) (fun H => H he))

lemma Plane.no_three_steps (P : Plane) (H : Candidate n r w)
    (K : Candidate (n+3*h) s u) (L : Candidate (n+3*h+3*j) v z)
    (hh : 0 < h) (hj : 0 < j) (xp : 0 < x) (h1 : P.onPoint x r w)
    (h2 : P.onPoint (2^h*x) s u) (h3 : P.onPoint (2^(h+j)*x) v z) : False := by
  let B := (2:ℤ)^h
  let T := (2:ℤ)^j
  let C := (2:ℤ)^(h+j)
  have bp : 0 < B := by unfold B; positivity
  have ht : 2 < T := K.not_two L hj
  have hC : C = B*T := pow_add _ _ _
  have L' : Candidate (n+3*(h+j)) v z := by
    rw [show n+3*(h+j) = n+3*h+3*j by omega]
    exact L
  let c := s-B*r
  let d := v-C*r
  let e := v-T*s
  have hs : s = B*r+c := by unfold c; ring
  have hv : v = C*r+d := by unfold d; ring
  have he : d = T*c+e := by unfold d e c; rw [hC]; ring
  obtain ⟨hc,_,co⟩ := H.step K hh
  obtain ⟨_,_,ho⟩ := H.step L' (by omega)
  obtain ⟨ep,eh,_⟩ := K.step L hj
  have hg := P.last_nonzero h1 h2 hs xp bp hc
  have k1 : P.G*(B^2*w-u) = P.F*B*x*c := P.relation h1 h2 hs
  have k2 : P.G*(C^2*w-z) = P.F*C*x*d := P.relation h1 h3 hv
  let a := B^2*w-3*B*r*c-u
  let b := C^2*w-3*C*r*d-z
  have hb : v*b = d*C^2*w+d^3-C^3+1 := by
    have hl := L'.eqn
    rw [pow_add,Nat.mul_comm 3 (h+j),pow_mul,H.eqn] at hl
    change (r^3+r*w+1)*C^3 = v^3+v*z+1 at hl
    unfold b
    rw [hv] at hl ⊢
    linear_combination hl
  apply Spacing.determinant_nonzero (a := a) rfl ht hC he ep eh co ho hb
  apply mul_left_cancel₀ hg
  unfold a b
  rw [hC] at k2 ⊢
  linear_combination T*d*k1-c*k2

theorem Plane.no_three (P : Plane) (H : P.meets n) (K : P.meets m) (L : P.meets l)
    (hnm : n < m) (hml : m < l) (e1 : n % 3 = m % 3) (e2 : m % 3 = l % 3) :
    False := by
  obtain ⟨h,hh,rfl⟩ : ∃ h, 0 < h ∧ m = n+3*h := ⟨m/3-n/3,by omega,by omega⟩
  obtain ⟨j,hj,rfl⟩ : ∃ j, 0 < j ∧ l = n+3*h+3*j := ⟨l/3-(n+3*h)/3,by omega,by omega⟩
  obtain ⟨_,_,H',h1⟩ := H
  obtain ⟨_,_,K',h2⟩ := K
  obtain ⟨_,_,L',h3⟩ := L
  rw [show (n+3*h)/3 = h+n/3 by omega,pow_add] at h2
  rw [show (n+3*h+3*j)/3 = (h+j)+n/3 by omega,pow_add] at h3
  exact P.no_three_steps H' K' L' hh hj (by positivity) h1 h2 h3

lemma Plane.residue_finite (P : Plane) (i : ℕ) :
    {n | P.meets n ∧ n % 3 = i}.Finite := by
  by_contra hi
  change {n | P.meets n ∧ n % 3 = i}.Infinite at hi
  obtain ⟨n,⟨H,hn⟩,_⟩ := hi.exists_gt 0
  obtain ⟨m,⟨K,hm⟩,hnm⟩ := hi.exists_gt n
  obtain ⟨l,⟨L,hl⟩,hml⟩ := hi.exists_gt m
  exact P.no_three H K L hnm hml (hn.trans hm.symm) (hm.trans hl.symm)

lemma Plane.finite (P : Plane) : {n | P.meets n}.Finite := by
  have hi : (⋃ i ∈ Set.Iio 3, {n | P.meets n ∧ n % 3 = i}).Finite :=
    (Set.finite_Iio (3:ℕ)).biUnion (fun i _ => P.residue_finite i)
  apply hi.subset
  intro n h
  exact Set.mem_iUnion₂.mpr ⟨n%3,Nat.mod_lt n (by decide),h,rfl⟩

lemma Failure.noncube (H : Failure n) : ¬ 3 ∣ n := by
  obtain ⟨k,p,q,rfl,hk,hp,hq,hp',h,hw,ha,he⟩ := H
  intro hd
  exact (not_lt_of_ge he) (hw.cube_index hk hp hq hp' h ha hd)

/-- The only covering hypothesis used here is supplied in the paper by
the Subspace Theorem. A finite initial segment may be omitted. -/
theorem finite_of_plane_cover (N : ℕ) (S : Set Plane) (hs : S.Finite)
    (cover : ∀ (n : ℕ) (r w : ℤ), N ≤ n → ¬ 3 ∣ n → Candidate n r w →
      ∃ P ∈ S, P.onPoint (2^(n/3)) r w) :
    {n | Failure n}.Finite := by
  have hu : (⋃ P ∈ S, {n | P.meets n}).Finite :=
    hs.biUnion (fun P _ => P.finite)
  apply ((Set.finite_Iio N).union hu).subset
  intro n h
  change Failure n at h
  rcases lt_or_ge n N with hn | hn
  · exact Or.inl hn
  obtain ⟨r,w,hc⟩ := h.candidate
  obtain ⟨P,hp,H⟩ := cover n r w hn h.noncube hc
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨P,hp,r,w,hc,H⟩)

end Iannucci
#print axioms Iannucci.Failure.candidate
#print axioms Iannucci.Failure.gap
#print axioms Iannucci.Plane.relation
#print axioms Iannucci.Plane.last_nonzero
#print axioms Iannucci.Plane.no_three_steps
#print axioms Iannucci.Plane.no_three
#print axioms Iannucci.Plane.residue_finite
#print axioms Iannucci.Plane.finite
#print axioms Iannucci.Failure.noncube
#print axioms Iannucci.finite_of_plane_cover
