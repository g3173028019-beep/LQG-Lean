import LQG.Kinematics.AffineWilsonStabilizer
import Mathlib.GroupTheory.GroupAction.Quotient
/-! The non-free group is a faithful group of R³ transformations.
Its stabilizer of an actual nonzero Wilson ket is a whole copy of R,
and its left cosets, rather than its elements, parametrize an orbit. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.AffineOrbit
open PL Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
@[ext] structure Param where
  a:ℝ
  b:ℝ
instance:Group Param where
  mul p q:=⟨p.a+Real.exp p.b*q.a,p.b+q.b⟩
  one:=⟨0,0⟩
  inv p:=⟨-(Real.exp (-p.b)*p.a),-p.b⟩
  mul_assoc p q h:=by
    apply Param.ext
    · change p.a+Real.exp p.b*q.a+Real.exp (p.b+q.b)*h.a=p.a+Real.exp p.b*(q.a+Real.exp q.b*h.a);rw [Real.exp_add];ring
    · change (p.b+q.b)+h.b=p.b+(q.b+h.b);ring
  one_mul p:=by
    apply Param.ext
    · change 0+Real.exp 0*p.a=p.a;simp
    · change 0+p.b=p.b;ring
  mul_one p:=by
    apply Param.ext
    · change p.a+Real.exp p.b*0=p.a;ring
    · change p.b+0=p.b;ring
  inv_mul_cancel p:=by
    apply Param.ext
    · change -(Real.exp (-p.b)*p.a)+Real.exp (-p.b)*p.a=0;ring
    · change -p.b+p.b=0;ring
def rho:Param→*Symmetry.G where
  toFun p:=elem p.a p.b
  map_one':=by apply Subtype.ext;apply Homeomorph.ext;intro p;change (elem 0 0).val p=p;rw [formula];funext i;fin_cases i <;> simp
  map_mul' p q:=(elem_comp ..).symm
theorem faithful:Function.Injective rho:=by
  intro p q eq
  have atp (v:Point):![v 0,v 1,Real.exp p.b*v 2+p.a*(v 0)^2]=![v 0,v 1,Real.exp q.b*v 2+q.a*(v 0)^2]:=by
    simpa only [rho,MonoidHom.coe_mk,OneHom.coe_mk,formula] using congrArg (fun k:Symmetry.G=>k.val v) eq
  apply Param.ext
  · simpa using congrFun (atp ![1,0,0]) 2
  · apply Real.exp_injective;simpa using congrFun (atp ![0,0,1]) 2
instance:MulAction Param ℝ where
  smul p s:=p.a+Real.exp p.b*s
  one_smul s:=by change 0+Real.exp 0*s=s;simp
  mul_smul p q s:=by change p.a+Real.exp p.b*q.a+Real.exp (p.b+q.b)*s=p.a+Real.exp p.b*(q.a+Real.exp q.b*s);rw [Real.exp_add];ring
theorem U_action (g:Param) (j:ℕ) (s:ℝ):Symmetry.fixedUnitary (rho g) (ket j s)=ket j (g•s):=actual_action .. 
abbrev Stab (s:ℝ):Subgroup Param:=MulAction.stabilizer Param s
theorem stab_criterion (g:Param) (j:ℕ) (s:ℝ):g∈Stab s ↔ Symmetry.fixedUnitary (rho g) (ket j s)=ket j s:=by
  change g•s=s ↔ _;rw [U_action,(ket_inj j).eq_iff]
def parametrizedStabilizer (s:ℝ):ℝ≃Stab s where
  toFun b:=⟨⟨(1-Real.exp b)*s,b⟩,by change (1-Real.exp b)*s+Real.exp b*s=s;ring⟩
  invFun g:=g.val.b
  left_inv _:=rfl
  right_inv g:=by
    apply Subtype.ext;apply Param.ext
    · have h:=g.property;change g.val.a+Real.exp g.val.b*s=s at h;dsimp;linarith
    · rfl
abbrev Q (s:ℝ):=Param ⧸ Stab s
def position (s:ℝ):Q s ≃ℝ:=Equiv.ofBijective (MulAction.ofQuotientStabilizer Param s)
  ⟨MulAction.injective_ofQuotientStabilizer Param s,fun t=>⟨QuotientGroup.mk (⟨t-s,0⟩:Param),by change t-s+Real.exp 0*s=t;simp⟩⟩
@[simp] theorem position_mk (g:Param) (s:ℝ):position s (QuotientGroup.mk g)=g•s:=rfl
#print axioms faithful
#print axioms stab_criterion
#print axioms position
end LQG.Kinematics.Graph.Curved.Atlas.AffineOrbit

