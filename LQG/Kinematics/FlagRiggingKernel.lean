import LQG.Kinematics.FlagLittleGroup
/-! For arbitrary finite flag spin decorations, not only closed loops:
average the *actual finite residual stabilizer orbit* first, then count
one copy of each embedded footprint. The resulting series has at most
one nonzero summand and gives the normalized orbit delta. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.FlagPW
open PL MeasureTheory
open Symmetry (G)
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev Pos (m:Mode):=G ⧸ MulAction.stabilizer G (stamp m)
def place (m:Mode):Pos m→Digon.Foot:=MulAction.ofQuotientStabilizer G (stamp m)
theorem place_inj (m:Mode):Function.Injective (place m):=MulAction.injective_ofQuotientStabilizer G (stamp m)
theorem place_mk (m:Mode) (F:G):place m (QuotientGroup.mk F)=F•stamp m:=rfl
theorem place_rep (m:Mode) (q:Pos m):q.out•stamp m=place m q:=by rw [←place_mk,QuotientGroup.out_eq']
def weight (m:Mode):ℂ:=(mult m:ℂ)⁻¹
def residual (m:Mode):BankH:=weight m • ∑t:Local m,basis t.val
theorem actual_local (m n:Mode):n∈({r:Mode | cls r=cls m ∧ stamp r=stamp m}:Set Mode) ↔
    ∃F:MulAction.stabilizer G (stamp m),F.val•m=n:=by
  constructor
  · rintro ⟨h,k⟩;obtain ⟨F,e⟩:=(same n m).mp h;refine ⟨⟨F,?_⟩,e⟩
    change F•stamp m=stamp m;rw [←stamp_move,e,k]
  · rintro ⟨F,rfl⟩;exact ⟨cls_move ..,(stamp_move ..).trans F.property⟩
theorem residual_at (F:G) (m n:Mode):
    inner ℂ (bankU F (residual m)) (basis n)=
      if cls n=cls m ∧ stamp n=F•stamp m then weight m else 0:=by
  have w:(starRingEnd ℂ) (weight m)=weight m:=by simp [weight]
  simp only [residual,map_smul,map_sum,inner_smul_left,sum_inner,permutation,orthonormal_iff_ite.mp orthonormal,w]
  by_cases cond:cls n=cls m ∧ stamp n=F•stamp m
  · let i:Local m:=⟨F⁻¹•n,by rw [cls_move];exact cond.1,by rw [stamp_move,cond.2,inv_smul_smul]⟩
    have one:F•i.val=n:=smul_inv_smul F n
    have off (k:Local m) (h:k≠i):F•k.val≠n:=by
      intro e;exact h (Subtype.ext ((smul_eq_iff_eq_inv_smul F).mp e))
    rw [if_pos cond,Finset.sum_eq_single i,if_pos one,mul_one]
    · intro k _ neq;exact if_neg (off k neq)
    · simp
  · have none (k:Local m):F•k.val≠n:=by
      rintro rfl;exact cond ⟨(cls_move ..).trans k.property.1,by rw [stamp_move,k.property.2]⟩
    simp only [if_neg cond,if_neg (none _),Finset.sum_const_zero,mul_zero]
theorem counted (m n:Mode):HasSum (fun q:Pos m=>inner ℂ (bankU q.out (residual m)) (basis n))
    (if cls n=cls m then weight m else 0):=by
  simp_rw [residual_at,place_rep]
  by_cases h:cls n=cls m
  · obtain ⟨F,e⟩:=(same n m).mp h;let q:Pos m:=QuotientGroup.mk F
    have matchq:stamp n=place m q:=by rw [←e,stamp_move];rfl
    have off (r:Pos m) (neq:r≠q):stamp n≠place m r:=fun p=>neq (place_inj m (p.symm.trans matchq))
    simp only [h,true_and,ite_true]
    simpa only [if_pos matchq] using (hasSum_single (f:=fun r:Pos m=>if stamp n=place m r then weight m else 0) q (fun r neq=>if_neg (off r neq)))
  · simp only [h,false_and,ite_false];exact hasSum_zero
#print axioms actual_local
#print axioms residual_at
#print axioms counted
end LQG.Kinematics.Graph.Curved.Atlas.FlagPW

