import LQG.Continuum.EPRLNativeMetricDifferential

/-! The exact native conormal relation and the rank-one coefficient
reconstruction in the original geometric EPRL rigidity proof. -/
namespace LQG.Continuum.EPRLNativeConormalRigidity
noncomputable section
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeMetricDifferential (castPoint)
open scoped BigOperators

abbrev Vec := Fin 4 → ℝ
def covector (f : Flag) (i : Fin 5) : Vec := castPoint (baryI f.order i.val)
def edgeVector (f : Flag) (j : Fin 5) : Vec :=
  castPoint (psub (pointChartI f.vs[j.val]!) (pointChartI f.vs[0]!))
def pair (v w : Vec) : ℝ := ∑ k,v k*w k
def weighted (f : Flag) (x : Fin 5 → ℝ) : Vec :=
  fun k => ∑ i,x i*covector f i k

theorem pair_cast (p q : Point) : pair (castPoint p) (castPoint q)=(dotI p q:ℝ) := by
  simp [pair,castPoint,dotI,Fin.sum_univ_succ]
  push_cast
  ring

theorem actual_dual_pair (f : Flag) (hf : f∈nativeFlags) (i j : Fin 5) :
    pair (covector f i) (edgeVector f j)=(if i=j then 1 else 0)-(if i=0 then 1 else 0) := by
  have h := List.all_eq_true.mp actual_barycentric_duality f hf
  unfold baryCheck at h
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
    j.val (List.mem_range.mpr j.isLt)
  have h'' := of_decide_eq_true h'
  rw [covector,edgeVector,pair_cast]
  have heq : (i.val=j.val) ↔ i=j := Fin.ext_iff.symm
  simp only [heq] at h''
  exact_mod_cast h''

theorem pair_weighted (f : Flag) (x : Fin 5→ℝ) (w : Vec) :
    pair (weighted f x) w=∑ i,x i*pair (covector f i) w := by
  simp only [pair,weighted,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem actual_weighted_eval (f : Flag) (hf : f∈nativeFlags)
    (x : Fin 5→ℝ) (j : Fin 5) :
    pair (weighted f x) (edgeVector f j)=x j-x 0 := by
  rw [pair_weighted]
  simp only [actual_dual_pair f hf, mul_sub,Finset.sum_sub_distrib, mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq',Finset.sum_ite_eq']
  simp

def sumBaryI (f : Flag) : Point :=
  padd (padd (padd (padd (baryI f.order 0) (baryI f.order 1)) (baryI f.order 2))
    (baryI f.order 3)) (baryI f.order 4)
theorem actual_bary_sum :
    nativeFlags.all (fun f=>decide (sumBaryI f=pzero))=true := by
  decide +kernel

theorem actual_sum_zero (f : Flag) (hf : f∈nativeFlags) :
    weighted f (fun _=>1)=0 := by
  have h : sumBaryI f=pzero :=
    of_decide_eq_true (List.all_eq_true.mp actual_bary_sum f hf)
  funext k
  fin_cases k
  · have hh := congrArg Point.a h
    simp [sumBaryI,padd,pzero] at hh
    simp [weighted,covector,castPoint,Fin.sum_univ_succ]
    exact_mod_cast (show _ from by simpa only [add_assoc] using hh)
  · have hh := congrArg Point.b h
    simp [sumBaryI,padd,pzero] at hh
    simp [weighted,covector,castPoint,Fin.sum_univ_succ]
    exact_mod_cast (show _ from by simpa only [add_assoc] using hh)
  · have hh := congrArg Point.c h
    simp [sumBaryI,padd,pzero] at hh
    simp [weighted,covector,castPoint,Fin.sum_univ_succ]
    exact_mod_cast (show _ from by simpa only [add_assoc] using hh)
  · have hh := congrArg Point.d h
    simp [sumBaryI,padd,pzero] at hh
    simp [weighted,covector,castPoint,Fin.sum_univ_succ]
    exact_mod_cast (show _ from by simpa only [add_assoc] using hh)

/-- Unique linear relation for the five actual geometric normals before
unit rescaling; no rank condition is assumed. -/
theorem actual_conormal_relation (f : Flag) (hf : f∈nativeFlags) (x : Fin 5→ℝ) :
    weighted f x=0 ↔ ∀ i,x i=x 0 := by
  constructor
  · intro h i
    have hh := actual_weighted_eval f hf x i
    rw [h] at hh
    simp [pair] at hh
    linarith
  · intro h
    have ht : x=fun _=>x 0 := funext h
    rw [ht]
    funext k
    have hz := congrFun (actual_sum_zero f hf) k
    simp only [weighted,one_mul,Pi.zero_apply] at hz
    simp only [weighted,Pi.zero_apply,←Finset.mul_sum]
    rw [hz,mul_zero]

/-- Every choice of four genuine native conormals is independent in the
coefficient sense, including deletion of the initially chosen vertex. -/
theorem actual_any_four_independent (f : Flag) (hf : f∈nativeFlags)
    (omitted : Fin 5) (x : Fin 5→ℝ) (ho : x omitted=0) (hc : weighted f x=0) :
    x=0 := by
  have h := (actual_conormal_relation f hf x).mp hc
  funext i
  rw [h i,←h omitted,ho]
  rfl

/-- This is precisely the row-completed simplicity/closure system in
the native geometric EPRL reconstruction. Normalizations are absorbed
into the bivector coefficients, after using the genuine covectors. -/
theorem actual_closed_coefficients_rank_one (f : Flag) (hf : f∈nativeFlags)
    (S : Fin 5→Fin 5→ℝ) (sym : ∀ i j,S i j=S j i)
    (closed : ∀ i,weighted f (S i)=0) :
    ∃ k:ℝ,∀ i j,S i j=k := by
  refine ⟨S 0 0,?_⟩
  intro i j
  have hi := (actual_conormal_relation f hf (S i)).mp (closed i)
  have h0 := (actual_conormal_relation f hf (S 0)).mp (closed 0)
  rw [hi j,sym i 0,h0 i]


/-- An actual native conormal cannot vanish. -/
theorem actual_covector_ne_zero (f : Flag) (hf : f∈nativeFlags) (i : Fin 5) :
    covector f i≠0 := by
  intro h
  by_cases h0 : i=0
  · have hd := actual_dual_pair f hf i (1:Fin 5)
    rw [h,h0] at hd
    norm_num [pair] at hd
  · have hd := actual_dual_pair f hf i i
    rw [h] at hd
    simp [pair,h0] at hd

/-- The actual bivector closure equations have the row-completion
form used in the existing native geometric saddle reconstruction. -/
def wedgeVanishing (v w : Vec) : Prop := ∀ i j,v i*w j=v j*w i

theorem wedge_proportional {v w : Vec} (hv : v≠0)
    (hw : wedgeVanishing v w) : ∃ c:ℝ,w=fun k=>c*v k := by
  have h : ∃ i,v i≠0 := by
    by_contra! hn
    apply hv
    funext i
    exact hn i
  obtain ⟨i,hi⟩ := h
  refine ⟨w i/v i,?_⟩
  funext j
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hi).2
  linarith [hw i j]

theorem weighted_row_shift (f : Flag) (x : Fin 5→ℝ) (i : Fin 5) (c : ℝ) :
    weighted f (fun j=>x j-(if j=i then c else 0)) =
      fun k=>weighted f x k-c*covector f i k := by
  funext k
  simp only [weighted,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- Actual off-diagonal bivector coefficients: simplicity leaves only a
scalar on each dual conormal wedge, and tetrahedral closure forces the
same scalar on every face of this physical simplex, after converting
the unit outward normals to its actual unnormalized covectors. -/
theorem actual_wedge_closure_rank_one (f : Flag) (hf : f∈nativeFlags)
    (S : Fin 5→Fin 5→ℝ) (sym : ∀ i j,S i j=S j i)
    (closed : ∀ i,wedgeVanishing (covector f i) (weighted f (S i))) :
    ∃ k:ℝ,∀ i j,i≠j→S i j=k := by
  choose c hc using fun i=>wedge_proportional (actual_covector_ne_zero f hf i) (closed i)
  let T (i j : Fin 5) := S i j-(if j=i then c i else 0)
  have hsym : ∀ i j,T i j=T j i := by
    intro i j
    by_cases hij : i=j
    · subst j
      rfl
    · simp [T,hij,Ne.symm hij,sym i j]
  have hclosed : ∀ i,weighted f (T i)=0 := by
    intro i
    change weighted f (fun j=>S i j-(if j=i then c i else 0))=0
    rw [weighted_row_shift,hc i]
    funext k
    simp
  obtain ⟨k,hk⟩ := actual_closed_coefficients_rank_one f hf T hsym hclosed
  refine ⟨k,?_⟩
  intro i j hij
  simpa [T,Ne.symm hij] using hk i j

#print axioms actual_wedge_closure_rank_one
#print axioms actual_dual_pair
#print axioms actual_conormal_relation
#print axioms actual_any_four_independent
#print axioms actual_closed_coefficients_rank_one
end
end LQG.Continuum.EPRLNativeConormalRigidity
