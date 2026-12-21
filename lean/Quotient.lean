import Shortlist


open Finset
namespace Iannucci
variable {M p q a x J t u L c i v : ℤ}

variable (S : Strip M p q a x J t u L c i v)
include S

lemma Strip.plus (hc : 0<c) : c*(L+1)≤u ∧ J+2≤v+c ∧ J*u+2≤x := by
  have hj := S.size
  have hv := S.lower
  have hl := S.upper
  have hp := S.gap.sum
  have hx := S.gap.size
  have hm := S.total
  have e := S.residue
  have hb := S.first
  have hf := S.last
  have hh : (L+1)*x≤p := by nlinarith
  have h1 : c*(L+1)≤u := by
    have h2 := mul_le_mul_of_nonneg_left hh hc.le
    have h3 := lt_of_mul_lt_mul_right (show c*(L+1)*x<(u+1)*x by linarith) (show 0≤x by omega)
    omega
  have h4 : (L+1)*(x+J)<p := by
    apply lt_of_mul_lt_mul_left _ hc.le
    nlinarith only [hf,e,mul_le_mul_of_nonneg_right h1 (show 0≤x+J by omega)]
  have h5 : J<v+c-1 := by linarith
  exact ⟨h1,by omega,by omega⟩

lemma Strip.negative_L (hc : c<0) : 2≤L := by
  have hx := S.gap.size
  have hp := S.gap.sum
  have hs := S.gap.small
  have hq := S.gap.larger
  have h1 : u*x<c*p := by linarith [S.residue,S.below]
  have hu : u<0 := by
    have h := mul_neg_of_neg_of_pos hc (show 0<p by omega)
    exact lt_of_mul_lt_mul_right (show u*x<0*x by linarith) (by omega)
  have h2 := lt_of_mul_lt_mul_right (show 1*p<L*p by linarith [S.line]) (show 0≤p by omega)
  omega

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c i v : ℤ}

variable (S : Strip M p q a x J t u L c i v)
include S

lemma Strip.minus (hc : c<0) : J+1≤L*(-c) ∧ (-c)*(2*L+1)< -2*u := by
  have hj := S.size
  have hv := S.lower
  have hl := S.upper
  have hp := S.gap.sum
  have hx := S.gap.size
  have hm := S.total
  have h1 : u*x<c*p := by linarith [S.residue,S.below]
  have h2 := S.coeff.2.2
  rw [abs_of_neg hc] at h2
  constructor
  · by_contra! g
    have gg : L*(-c)≤J := by omega
    have hn : 1≤ -c := by omega
    have h3 : L≤J := by nlinarith
    have h4 : -c≤J := by nlinarith
    have h5 : (L+1)*x≤p := by nlinarith
    have h6 : u<c*(L+1) := by
      apply lt_of_mul_lt_mul_right _ (show 0≤x by omega)
      nlinarith only [h1,mul_le_mul_of_nonpos_left h5 hc.le]
    have h7 : p≤(L+1)*(x+J) := by linarith
    have h8 := mul_le_mul_of_nonpos_left h7 hc.le
    have h9 := mul_le_mul_of_nonneg_right (show u≤c*(L+1)-1 by omega) (show 0≤x+J by omega)
    nlinarith only [h8,h9,S.final,S.residue,hj]
  · have h3 : (2*L+1)*x<2*p := by nlinarith
    apply lt_of_mul_lt_mul_right _ (show 0≤x by omega)
    nlinarith only [h1,mul_lt_mul_of_neg_left h3 hc]

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c i v : ℤ}

variable (S : Strip M p q a x J t u L c i v)
include S

lemma Strip.both :
    J+1≤L* |c| ∧ J* |c| * (2*L+1)+4<2*x := by
  have hj := S.size
  have hv := S.lower
  have hl := S.upper
  have ht := S.first
  have hh := S.below
  have hf := S.final
  rcases lt_or_gt_of_ne S.coeff.1 with hc|hc
  · obtain ⟨h1,h2⟩ := S.minus hc
    rw [abs_of_neg hc]
    refine ⟨h1,?_⟩
    have h3 : J*(-u)+2≤x := by linarith [show 1≤t+J*u by omega,show t+1≤x by omega]
    nlinarith only [h3,mul_lt_mul_of_pos_left h2 (show 0<J by omega)]
  · obtain ⟨h1,h2,h3⟩ := S.plus hc
    rw [abs_of_pos hc]
    have h4 : J+1≤L*c := by
      nlinarith [mul_nonneg (show 0≤L-1 by omega) (show 0≤c-1 by omega)]
    have h5 : c*(2*L+1)<2*u := by linarith
    exact ⟨h4,by nlinarith only [h3,mul_lt_mul_of_pos_left h5 (show 0<J by omega)]⟩

lemma Strip.large (hl : 2≤L) :
    J* |c| * L^2<M ∧ (J+1)*(2*J+3)<M := by
  have hj := S.size
  have hv := S.lower
  have hm := S.total
  obtain ⟨h1,h2⟩ := S.both
  have h3 := mul_lt_mul_of_pos_left h2 (show 0<L by omega)
  have h4 := neg_le_abs c
  have h5 : 2* |c|≤L* |c| := mul_le_mul_of_nonneg_right hl (abs_nonneg c)
  have h6 : 2*J≤L*J := mul_le_mul_of_nonneg_right hl (by omega)
  have h7 : J* |c| *L*(2*L+1)+4*L+2*L*J-2* |c| <2*M := by linarith
  have h8 : 2*J* |c| *L^2+4*L+2*L*J<2*M := by
    have h9 := mul_le_mul_of_nonneg_right hj (mul_nonneg (show 0≤L by omega) (abs_nonneg c))
    nlinarith only [h9,h7,h5]
  constructor
  · linarith
  · have h9 := mul_le_mul_of_nonneg_left (show 5≤2*L+1 by omega)
      (show 0≤J* |c| *L from mul_nonneg (mul_nonneg (by omega) (abs_nonneg c)) (by omega))
    have hd := mul_le_mul_of_nonneg_left h1 (show 0≤5*J-1 by omega)
    nlinarith only [h5,h6,h7,h9,hd,hl,sq_nonneg (J-1)]

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c i v : ℤ}

variable (S : Strip M p q a x J t u L c i v)
include S

lemma Strip.one (hl : L=1) :
    J* |c| *L^2<M ∧ (J+1)*(2*J+3)≤M ∧
    (M=(J+1)*(2*J+3) → p=2*M-2*J-1 ∧ q=2*M+1 ∧ t=1) := by
  have hj := S.size
  have hv : v=1 := by have := S.lower;have := S.upper;omega
  have hc : 0<c := by
    rcases lt_or_gt_of_ne S.coeff.1 with h|h
    · have := S.negative_L h
      omega
    · exact h
  obtain ⟨hu,hv',hx⟩ := S.plus hc
  have hm := S.total
  have hp := S.gap.sum
  have hq := S.line
  have hs := S.gap.small
  have hb := S.gap.size
  have he := S.residue
  have ht := S.first
  have hf := S.last
  have hd : J+1≤c := by omega
  subst L v
  rw [abs_of_pos hc,one_pow,mul_one]
  have hz := mul_le_mul_of_nonneg_left hu (show 0≤J by omega)
  refine ⟨by nlinarith,?_⟩
  by_cases hh : c=J+1
  · have h1 : u=2*c := by
      by_contra! h
      have h2 := mul_le_mul_of_nonneg_right (show 2*c+1≤u by omega) (show 0≤x+J by omega)
      have h3 : p=2*x+J+c := by linarith
      rw [h3,hh] at he
      rw [hh] at h2
      nlinarith only [hf,h2,he,hb]
    have h4 : p=2*x+J+c := by linarith
    rw [h4,h1,hh] at he
    have h5 : M=(J+1)*(2*J+3)+t-1 := by linarith
    exact ⟨by omega,fun h => ⟨by omega,by omega,by omega⟩⟩
  · have h2 := mul_le_mul_of_nonneg_left (show J+2≤c by omega) (show 0≤J by omega)
    have h3 : (J+1)*(2*J+3)<M := by linarith
    exact ⟨h3.le,by omega⟩

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c i v : ℤ}

variable (S : Strip M p q a x J t u L c i v)
include S

lemma Strip.sharp :
    J* |c| *L^2<M ∧ (J+1)*(2*J+3)≤M ∧
    (M=(J+1)*(2*J+3) → p=2*M-2*J-1 ∧ q=2*M+1 ∧ t=1) := by
  by_cases h : L=1
  · exact S.one h
  have hv := S.lower
  have hl := S.upper
  obtain ⟨h1,h2⟩ := S.large (by omega)
  exact ⟨h1,h2.le,by omega⟩

lemma Strip.balance : (J+1)*L*(J+1+L)<2*M := by
  have hj := S.size
  have hv := S.lower
  have hm := S.total
  have hh := S.upper
  by_cases ha : L=1
  · rw [ha]
    nlinarith only [S.sharp.2.1,hj,sq_nonneg J]
  have hl : 2≤L := by omega
  obtain ⟨h1,h2⟩ := S.both
  have h3 := mul_lt_mul_of_pos_left h2 (show 0<L by omega)
  have h4 := neg_le_abs c
  have h5 : 2* |c|≤L* |c| := mul_le_mul_of_nonneg_right hl (abs_nonneg c)
  have h7 : 2*J* |c| *L^2+4*L+2*L*J<2*M := by
    have h9 := mul_le_mul_of_nonneg_right hj (mul_nonneg (show 0≤L by omega) (abs_nonneg c))
    nlinarith only [h9,h3,h5,h4,hm,hv]
  have hc : 1≤ |c| := by
    rcases lt_or_gt_of_ne S.coeff.1 with e|e
    · rw [abs_of_neg e];omega
    · rw [abs_of_pos e];omega
  have h8 : |c| * (J-1)≤2*J* |c| -J-1 := by nlinarith
  have h9 := mul_le_mul_of_nonneg_left h1 (show 0≤(J-1)*L from
    mul_nonneg (by omega) (by omega))
  nlinarith only [h7,h9,mul_le_mul_of_nonneg_right h8 (sq_nonneg L),hl]

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c i v : ℤ}

variable (S : Strip M p q a x J t u L c i v)
include S

/-- A subquadratic bound on the excess, for every nonzero J. -/
lemma Strip.cube : i^3<M^2 ∧ a^3<M^2*p^3 := by
  have hj := S.size
  have hv := S.lower
  have hl := S.upper
  have hm := S.gap.base
  have hp := S.gap.sum
  have hx := S.gap.size
  have ha := S.gap.positive
  have he := S.start
  have ht := S.first
  have hi : 1≤i := by nlinarith [S.link]
  have h1 : i≤(J+1)*L := by linarith [S.link]
  have h2 : i*(J+1+L)<2*M :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (by omega)) S.balance
  have h3 : 4*i≤(J+1+L)^2 := by nlinarith only [h1,sq_nonneg (J+1-L)]
  have h4 := mul_self_lt_mul_self (show 0≤i*(J+1+L) from mul_nonneg (by omega) (by omega)) h2
  have h5 : i^3<M^2 := by
    nlinarith only [h4,mul_le_mul_of_nonneg_left h3 (sq_nonneg i)]
  have h6 : 0<p := by omega
  have h7 : a<i*p := by omega
  have h8 : a^3<(i*p)^3 := by gcongr
  rw [mul_pow] at h8
  exact ⟨h5,h8.trans (mul_lt_mul_of_pos_right h5 (by positivity))⟩

lemma Strip.jsquare : J^2<M := by
  have := S.size
  nlinarith [S.sharp.2.1]

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c i v : ℤ}

/-- Recovery of the quotient bound recorded by Yu, with necessary
conditions for equality when J is positive. -/
theorem Gap.quotient (G : Gap M p q a x J) :
    (J+1)*(2*J+3)≤M ∧ J^2<M ∧
    (0<J → M=(J+1)*(2*J+3) → p=2*M-2*J-1 ∧ q=2*M+1) := by
  have hh := G.jrange.1
  by_cases h : J=0
  · subst J
    have := G.base
    norm_num
    omega
  obtain ⟨t,u,L,c,i,v,S⟩ := G.strip (by omega)
  exact ⟨S.sharp.2.1,S.jsquare,fun _ h' => ⟨(S.sharp.2.2 h').1,(S.sharp.2.2 h').2.1⟩⟩

theorem Gap.subquadratic (G : Gap M p q a x J) (ha : q≤a) :
    a^3<M^2*p^3 ∧ a^3<8*M^5 := by
  have h := G.high
  have hj := G.jrange.1
  have h1 : 1≤J := by
    by_contra! e
    rw [show J=0 by omega] at h
    linarith
  obtain ⟨t,u,L,c,i,v,S⟩ := G.strip h1
  have hh := S.cube.2
  have hm := G.base
  have hp := G.sum
  have hx := G.size
  have hs := G.small
  have h2 : p^3<(2*M)^3 := by gcongr <;> omega
  have h3 : 0<M := by omega
  have h4 := mul_lt_mul_of_pos_left h2 (show 0<M^2 by positivity)
  exact ⟨hh,hh.trans (by nlinarith only [h4])⟩

theorem Weird.subquadratic {k p q : ℕ} (hw : Weird (2^k*p*q))
    (hk : 1≤k) (hp : Nat.Prime p) (hq : Nat.Prime q) (hp' : 2<p) (h : p<q)
    (ha : q≤excess (2^k*p*q)) :
    let M : ℤ := 2^(k+1)-1
    let a : ℤ := excess (2^k*p*q)
    a^3<M^2*(p:ℤ)^3 ∧ a^3<8*M^5 := by
  exact (hw.lift hk hp hq hp' h).2.subquadratic (by exact_mod_cast ha)

end Iannucci


#print axioms Iannucci.Strip.plus
#print axioms Iannucci.Strip.negative_L
#print axioms Iannucci.Strip.minus
#print axioms Iannucci.Strip.both
#print axioms Iannucci.Strip.large
#print axioms Iannucci.Strip.one
#print axioms Iannucci.Strip.sharp
#print axioms Iannucci.Strip.balance
#print axioms Iannucci.Strip.cube
#print axioms Iannucci.Strip.jsquare
#print axioms Iannucci.Gap.quotient
#print axioms Iannucci.Gap.subquadratic
#print axioms Iannucci.Weird.subquadratic
