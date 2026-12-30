import LQG.Kinematics.IntrinsicDiffFlagStabilizers
/-! Actual full-analytic-group coset sum. Distinct placements of a marked
incidence support are orthogonal; true residual graph symmetries are first
averaged over their finite action. This extends the established finite
stabilizer-counting argument to the intrinsic unoriented analytic lines. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Orbits
open PL Set MeasureTheory
open scoped Pointwise InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev Pos (m:Mode):=Diff ⧸ MulAction.stabilizer Diff (footprint m)
def place (m:Mode):Pos m→(Set Flag):=MulAction.ofQuotientStabilizer Diff (footprint m)
theorem place_inj (m:Mode):Function.Injective (place m):=MulAction.injective_ofQuotientStabilizer Diff (footprint m)
theorem place_mk (m:Mode) (F:Diff):place m (QuotientGroup.mk F)=F•footprint m:=rfl
theorem place_rep (m:Mode) (q:Pos m):q.out•footprint m=place m q:=by rw [←place_mk,QuotientGroup.out_eq']
def weight (m:Mode):ℂ:=(mult m:ℂ)⁻¹
def residual (m:Mode):Bipartite.BankH:=weight m • ∑t:Local m,IndexFourier.basis t.val
theorem actual_local (m n:Mode):n∈({r:Mode | cls r=cls m ∧ footprint r=footprint m}:Set Mode) ↔
    ∃F:MulAction.stabilizer Diff (footprint m),F.val•m=n:=by
  constructor
  · rintro ⟨h,k⟩;obtain ⟨F,e⟩:=(same n m).mp h;refine ⟨⟨F,?_⟩,e⟩
    change F•footprint m=footprint m;rw [←footprint_move,e,k]
  · rintro ⟨F,rfl⟩;exact ⟨cls_move ..,(footprint_move ..).trans F.property⟩
theorem residual_at (F:Diff) (m n:Mode):
    inner ℂ (bankU F (residual m)) (IndexFourier.basis n)=
      if cls n=cls m ∧ footprint n=F•footprint m then weight m else 0:=by
  have w:(starRingEnd ℂ) (weight m)=weight m:=by simp [weight]
  simp only [residual,map_smul,map_sum,inner_smul_left,sum_inner,moved,orthonormal_iff_ite.mp (IndexFourier.orthonormal (I:=Flag)),w]
  by_cases cond:cls n=cls m ∧ footprint n=F•footprint m
  · let i:Local m:=⟨F⁻¹•n,by rw [cls_move];exact cond.1,by rw [footprint_move,cond.2,inv_smul_smul]⟩
    have one:F•i.val=n:=smul_inv_smul F n
    have off (k:Local m) (h:k≠i):F•k.val≠n:=by
      intro e;exact h (Subtype.ext ((smul_eq_iff_eq_inv_smul F).mp e))
    rw [if_pos cond,Finset.sum_eq_single i,if_pos one,mul_one]
    · intro k _ neq;exact if_neg (off k neq)
    · simp
  · have none (k:Local m):F•k.val≠n:=by
      rintro rfl;exact cond ⟨(cls_move ..).trans k.property.1,by rw [footprint_move,k.property.2]⟩
    simp only [if_neg cond,if_neg (none _),Finset.sum_const_zero,mul_zero]
theorem counted (m n:Mode):HasSum (fun q:Pos m=>inner ℂ (bankU q.out (residual m)) (IndexFourier.basis n))
    (if cls n=cls m then weight m else 0):=by
  simp_rw [residual_at,place_rep]
  by_cases h:cls n=cls m
  · obtain ⟨F,e⟩:=(same n m).mp h;let q:Pos m:=QuotientGroup.mk F
    have matchq:footprint n=place m q:=by rw [←e,footprint_move];rfl
    have off (r:Pos m) (neq:r≠q):footprint n≠place m r:=fun p=>neq (place_inj m (p.symm.trans matchq))
    simp only [h,true_and,ite_true]
    simpa only [if_pos matchq] using (hasSum_single (f:=fun r:Pos m=>if footprint n=place m r then weight m else 0) q (fun r neq=>if_neg (off r neq)))
  · simp only [h,false_and,ite_false];exact hasSum_zero
#print axioms actual_local
#print axioms counted
end LQG.Kinematics.Graph.AnalyticLines.Orbits
