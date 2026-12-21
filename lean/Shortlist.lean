import Weird


open Finset
namespace Iannucci
variable {M p q a x J t u L c i v : ℤ}

/-- Parameters recording the initial and final quotients in the gap. -/
structure Strip (M p q a x J t u L c i v : ℤ) : Prop where
  gap : Gap M p q a x J
  size : 1≤J
  first : 0<t
  below : t<x
  line : q=L*p+u
  residue : t=(u+1)*x-c*p
  final : 0<t+J*u
  last : t+J*u<x
  start : a+t=i*p
  link : i=J*L+v
  total : M=L*x+L*J+v+c-1
  lower : 1≤v
  upper : v≤L

lemma inside {x J t u : ℤ} (hj : 1≤J) (h0 : 0<t) (ht : t<x)
    (l : 0<t+J*u) (h : t+J*u<x) : -x<u ∧ u<x := by
  rcases le_total u 0 with hu|hu
  · have := mul_le_mul_of_nonpos_right hj hu
    omega
  · have := mul_le_mul_of_nonneg_right hj hu
    omega

lemma Gap.strip (G : Gap M p q a x J) (hj : 1≤J) :
    ∃ t u L c i v, Strip M p q a x J t u L c i v := by
  obtain ⟨t,u,L,c,h0,ht,f,e,l,h⟩ := G.progression hj
  have hm := G.sum
  have hs := G.small
  have hp : 0<p := by omega
  let i := M+1-L*x-c
  let v := i-J*L
  have he : a+t=i*p := by
    unfold i
    linear_combination G.excess-x*f+e-hm
  have hv : v*p=a-J*q+(t+J*u) := by
    unfold v
    linear_combination -he+J*f
  have h1 : 1≤v := by
    have hh : 0*p<v*p := by rw [hv];linarith [G.low]
    have := lt_of_mul_lt_mul_right hh hp.le
    omega
  have h2 : v≤L := by
    have hu := (inside hj h0 ht l h).2
    have hh : v*p<(L+1)*p := by rw [hv];linarith [G.high]
    have := lt_of_mul_lt_mul_right hh hp.le
    omega
  exact ⟨t,u,L,c,i,v,G,hj,h0,ht,f,e,l,h,he,
    by unfold v;ring,by unfold v i;ring,h1,h2⟩

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c i v : ℤ}

variable (S : Strip M p q a x J t u L c i v)
include S

lemma Strip.coeff : c≠0 ∧ J* |c| * M<x*x ∧ |c| * 2<x := by
  have hx := S.gap.size
  have hm := S.gap.sum
  have hs := S.gap.small
  have ht := S.first
  have ht' := S.below
  have g := S.residue
  have hj := S.size
  have e : c≠0 := by
    intro h
    rw [h,zero_mul,sub_zero] at g
    rcases le_or_gt (u+1) 0 with f|f
    · nlinarith
    · nlinarith [show 1≤u+1 by omega]
  have z : |c| * M < |u| * x ∧ |c| * 2≤|u| := by
    rcases lt_or_gt_of_ne e with d|d
    · have h : u*x<c*p := by linarith
      have h1 := mul_lt_mul_of_neg_left (show 2*x<p by omega) d
      have h2 := lt_of_mul_lt_mul_right (show u*x<2*c*x by linarith) (show 0≤x by omega)
      rw [abs_of_neg d]
      have hu := neg_le_abs u
      constructor
      · nlinarith only [h,mul_le_mul_of_nonneg_right hu (show 0≤x by omega),
          mul_neg_of_neg_of_pos d (show 0<x by omega),congrArg (c*·) hm]
      · omega
    · have h : c*M<u*x := by
        have he := mul_le_mul_of_nonneg_right (show 1≤c by omega) (show 0≤x by omega)
        nlinarith only [congrArg (c*·) hm,g,ht,he]
      have h1 := mul_lt_mul_of_pos_left (show 2*x<p by omega) d
      have h2 := lt_of_mul_lt_mul_right (show 2*c*x<(u+1)*x by linarith) (by omega)
      rw [abs_of_pos d]
      have hu := le_abs_self u
      exact ⟨lt_of_lt_of_le h (mul_le_mul_of_nonneg_right hu (by omega)),by omega⟩
  have k : J* |u|<x := by
    rcases le_total u 0 with h|h
    · rw [abs_of_nonpos h]
      linarith [S.final]
    · rw [abs_of_nonneg h]
      linarith [S.last]
  have kk := mul_le_mul_of_nonneg_right hj (abs_nonneg u)
  refine ⟨e,?_,by omega⟩
  nlinarith only [mul_lt_mul_of_pos_left z.1 (show 0<J by omega),
    mul_lt_mul_of_pos_right k (show 0<x by omega)]

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c i v : ℤ}

variable (S : Strip M p q a x J t u L c i v)
include S

lemma Strip.width : (i-1)*x<(J+1)*M ∧ i* |c| < 3*x ∧ 1≤i ∧ i≤2*x := by
  have hx := S.gap.size
  have hm := S.gap.sum
  have hs := S.gap.small
  have h0 := S.start
  have ht := S.below
  have hj := S.size
  have hq := S.gap.short_q hj (r:=x) (d:=M) (by omega) (by omega) (by ring_nf;omega)
  have h1 : (i-1)*x<(J+1)*M := by
    apply lt_of_mul_lt_mul_right _ (show 0≤p by omega)
    have h2 : (i-1)*p<(J+1)*q := by linarith [S.gap.high]
    nlinarith only [mul_lt_mul_of_pos_left hq (show 0<J+1 by omega),
      mul_lt_mul_of_pos_right h2 (show 0<x by omega)]
  obtain ⟨hc,hb,ha⟩ := S.coeff
  have hc' : 1≤ |c| := by
    rcases lt_or_gt_of_ne hc with hl|hl
    · rw [abs_of_neg hl];omega
    · rw [abs_of_pos hl];omega
  have h2 : (i-1)* |c| <2*x := by
    apply lt_of_mul_lt_mul_right _ (show 0≤x by omega)
    have h3 : (i-1)*x<2*J*M := by nlinarith only [h1,
        mul_le_mul_of_nonneg_right (show J+1≤2*J by omega) (show 0≤M by omega)]
    nlinarith only [hb,mul_lt_mul_of_pos_right h3 (show 0< |c| by omega)]
  have hl : 1≤i := by
    have := S.link
    have := S.upper
    have := S.lower
    nlinarith
  exact ⟨h1,by linarith,hl,by nlinarith [mul_le_mul_of_nonneg_left hc' (show 0≤i-1 by omega)]⟩

lemma Strip.location : 1≤L ∧ M/x-2≤L ∧ L≤M/x+1 ∧ c=M+1-L*x-i := by
  have hx := S.gap.size
  have ha := S.lower
  have hb := S.upper
  have hc := S.coeff.2.2
  obtain ⟨_,_,hl,hh⟩ := S.width
  have h : c=M+1-L*x-i := by linarith [S.link,S.total]
  have hc' := le_abs_self c
  have hc'' := neg_le_abs c
  have h1 := (Int.ediv_lt_iff_lt_mul (show 0<x by omega)).mpr (show M<(L+3)*x by linarith)
  have h2 := (Int.le_ediv_iff_mul_le (show 0<x by omega)).mpr (show (L-1)*x≤M by linarith)
  exact ⟨by omega,by omega,by omega,h⟩

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c i v : ℤ}

/-- The intervals used by the first enumerator. -/
def shortlisted (M x i : ℤ) : Prop :=
  i≤M/x+1 ∨ ∃ L : ℤ, 1≤L ∧ M/x-2≤L ∧ L≤M/x+1 ∧
    let d := M+1-L*x
    let r := (6*x-1)/ |d|
    d=0 ∨ i≤r ∨ |d-i|≤r

lemma small_product {d : ℤ} (hi : 1≤i) (h : i* |d-i| <3*x) (hd : d≠0) :
    i≤(6*x-1)/ |d| ∨ |d-i|≤(6*x-1)/ |d| := by
  have hd' : 0< |d| := by
    rcases lt_or_gt_of_ne hd with e|e
    · rw [abs_of_neg e];omega
    · rw [abs_of_pos e];omega
  have g : |d|≤ |d-i|+i := by
    have h1 := le_abs_self (d-i)
    have h2 := neg_le_abs (d-i)
    rcases le_total d 0 with e|e
    · rw [abs_of_nonpos e];omega
    · rw [abs_of_nonneg e];omega
  rw [Int.le_ediv_iff_mul_le hd',Int.le_ediv_iff_mul_le hd']
  rcases le_total i |d-i| with e|e
  · left
    have := mul_le_mul_of_nonneg_left (show |d|≤2* |d-i| by omega) (show 0≤i by omega)
    have : i* |d| <6*x := by linarith
    omega
  · right
    have := mul_le_mul_of_nonneg_left (show |d|≤2*i by omega) (abs_nonneg (d-i))
    have : |d-i| * |d| <6*x := by nlinarith
    omega

lemma Strip.filter (S : Strip M p q a x J t u L c i v) : shortlisted M x i := by
  obtain ⟨hh,h1,h2,h3⟩ := S.location
  obtain ⟨_,hz,hi,_⟩ := S.width
  refine .inr ⟨L,hh,h1,h2,?_⟩
  dsimp only
  by_cases h : M+1-L*x=0
  · exact .inl h
  rw [h3] at hz
  exact .inr (small_product hi hz h)

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c i v : ℤ}

lemma Gap.jzero (G : Gap M p q a x J) (hj : J=0)
    (ht : t<x) (he : a+t=i*p) : i≤M/x+1 := by
  have hp := G.sum
  have hx := G.size
  have hs := G.small
  have hq : a<q := by have := G.high;rw [hj] at this;linarith
  have h1 : (i-1)*p<a := by linarith
  have h2 : (i-1)*x<M := by
    apply lt_of_mul_lt_mul_right _ (show 0≤p by omega)
    have h3 := mul_lt_mul_of_pos_left hq (show 0<x by omega)
    have h4 := mul_lt_mul_of_pos_left h1 (show 0<x+1 by omega)
    have h5 := mul_lt_mul_of_pos_left (show x<p by omega) (show 0<M by omega)
    -- Multiplication by (x+1) gives the divisibility-free estimate.
    apply lt_of_mul_lt_mul_left _ (show 0≤x+1 by omega)
    have h6 : (x+1)*((i-1)*p)<M*(p+1) := by linarith [G.excess]
    nlinarith only [mul_lt_mul_of_pos_left h6 (show 0<x by omega),h5]
  have := (Int.le_ediv_iff_mul_le (show 0<x by omega)).mpr h2.le
  omega

/-- No missed q: a weird input admits one of the shortlisted indices
and its q is recovered by a single integer division. -/
theorem Gap.recover (G : Gap M p q a x J) :
    ∃ i : ℤ, 1≤i ∧ i≤M ∧ shortlisted M x i ∧
      q=(M*(p+1)-i*p+x-1)/x ∧ 0<i*p-a ∧ i*p-a<x := by
  have hp := G.sum
  have hx := G.size
  have hs := G.small
  have hq := G.larger
  have hh : 0<p := by omega
  have ex : ∃ i t : ℤ, 0<t ∧ t<x ∧ a+t=i*p ∧ shortlisted M x i := by
    by_cases hj : J=0
    · obtain ⟨k,b,g,h,e⟩ := G.residue (j:=0) le_rfl (by omega)
      have hk : a+b=k*p := by linarith
      exact ⟨k,b,g,h,hk,.inl (G.jzero hj h hk)⟩
    have hj' := G.jrange.1
    obtain ⟨b,w,d,c,k,l,S⟩ := G.strip (by omega)
    exact ⟨k,b,S.first,S.below,S.start,S.filter⟩
  obtain ⟨i,t,h0,ht,he,hw⟩ := ex
  have h1 : 0*p<i*p := by linarith [G.positive]
  have h2 : i*p<(M+1)*p := by
    have h := mul_le_mul_of_nonneg_right (show 1≤x by omega) (show 0≤q by omega)
    linarith [G.excess]
  have h3 := lt_of_mul_lt_mul_right h1 hh.le
  have h4 := lt_of_mul_lt_mul_right h2 hh.le
  refine ⟨i,by omega,by omega,hw,?_,by omega,by omega⟩
  have h5 := (Int.le_ediv_iff_mul_le (show 0<x by omega)).mpr
    (show q*x≤M*(p+1)-i*p+x-1 by linarith [G.excess,show t≤x-1 by omega])
  have h6 := (Int.ediv_lt_iff_lt_mul (show 0<x by omega)).mpr
    (show M*(p+1)-i*p+x-1<(q+1)*x by linarith [G.excess])
  omega

end Iannucci


open Finset
namespace Iannucci
variable {M p q a x J t u L c i v : ℤ}

/-- Checking the two endpoints is sufficient. -/
theorem endpoint_suffices (hm : 0<M) (hp : p=M+x)
    (ha : a+t=i*p) (hq : q=L*p+u)
    (ht : 0<t) (ht' : t<x) (h : 0<t+J*u) (h' : t+J*u<x)
    {j : ℤ} (hj : 0≤j) (hj' : j≤J) : M<(a-j*q)%p := by
  have he : a-j*q=p-(t+j*u)+(i-j*L-1)*p := by
    linear_combination ha-j*hq
  have h1 : 0<t+j*u ∧ t+j*u<x := by
    rcases le_total u 0 with e|e
    · have h2 := mul_le_mul_of_nonpos_right hj' e
      have h3 := mul_nonpos_of_nonneg_of_nonpos hj e
      omega
    · have h2 := mul_le_mul_of_nonneg_right hj' e
      have h3 := mul_nonneg hj e
      omega
  rw [he, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- In the nontrivial case the step is the unique least absolute residue. -/
theorem Strip.nearest (S : Strip M p q a x J t u L c i v) : -p<2*u ∧ 2*u<p := by
  have := inside S.size S.first S.below S.final S.last
  have := S.gap.sum
  have := S.gap.small
  omega

end Iannucci


#print axioms Iannucci.Gap.strip
#print axioms Iannucci.inside
#print axioms Iannucci.Strip.coeff
#print axioms Iannucci.Strip.width
#print axioms Iannucci.Strip.location
#print axioms Iannucci.small_product
#print axioms Iannucci.Strip.filter
#print axioms Iannucci.Gap.jzero
#print axioms Iannucci.Gap.recover
#print axioms Iannucci.endpoint_suffices
#print axioms Iannucci.Strip.nearest
