import LQG.Kinematics.AnchoredColorSectors
/-! Although the ambient stabilizer of a colored embedded graph may
be infinite, on its entire Gauss intertwiner space its action factors
through an explicitly constructed finite permutation image. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
open PL MeasureTheory Spin
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev Little (n:Pin.Color):=MulAction.stabilizer G n
def site (n:Pin.Color) (A:Little n) (i:n.support):n.support:=⟨dest A.val i.val,by
  have e:motion A.val n=n:=A.property
  have q:n (dest A.val i.val)=n i.val:=(congrArg (fun m:Pin.Color=>m (dest A.val i.val)) e).symm.trans (motion_at A.val n i.val)
  rw [Finsupp.mem_support_iff,q];exact Finsupp.mem_support_iff.mp i.property⟩
def sites (n:Pin.Color) (A:Little n):Equiv.Perm n.support where
  toFun:=site n A
  invFun:=site n A⁻¹
  left_inv i:=Subtype.ext (by change dest A.val⁻¹ (dest A.val i.val)=i.val;rw [dest_mul,inv_mul_cancel,dest_one])
  right_inv i:=Subtype.ext (by change dest A.val (dest A.val⁻¹ i.val)=i.val;rw [dest_mul,mul_inv_cancel,dest_one])
def residual (n:Pin.Color):Little n→*Equiv.Perm n.support where
  toFun:=sites n
  map_one':=by apply Equiv.ext;intro i;exact Subtype.ext (dest_one i.val)
  map_mul' A B:=by apply Equiv.ext;intro i;exact Subtype.ext (dest_mul A.val B.val i.val).symm
theorem same_action (n:Pin.Color) (F K:G) (onSites:∀i∈n.support,dest F i=dest K i) (v:Hilbert) (h:v∈space n):U F v=U K v:=by
  have a:readAt F n.support=readAt K n.support:=by
    apply Function.Embedding.ext;intro i;exact congrArg Pin.inc (onSites i.val i.property)
  have inc:space n≤((U F).toLinearMap-(U K).toLinearMap).ker:=by
    apply Submodule.span_le.mpr;rintro _ ⟨p,rfl⟩;change U F (Pin.bare n p)-U K (Pin.bare n p)=0
    apply sub_eq_zero.mpr;apply Pin.compare.injective;rw [Pin.bare,transport_chart,transport_chart,a]
  exact sub_eq_zero.mp (inc h)
theorem residual_factors (n:Pin.Color) (A B:Little n) (eq:residual n A=residual n B) (v:SpinChart.fixed) (h:v∈block n):gauss A.val v=gauss B.val v:=by
  apply Subtype.ext;apply same_action n A.val B.val _ v.val h
  intro i hi;exact congrArg Subtype.val (Equiv.congr_fun eq (⟨i,hi⟩:n.support))
def fixedBlock (n:Pin.Color):Submodule ℂ SpinChart.fixed where
  carrier:={x|x∈block n ∧ ∀A:Little n,gauss A.val x=x}
  zero_mem':=⟨(block n).zero_mem,fun _=>map_zero _⟩
  add_mem' {x y} hx hy:=⟨(block n).add_mem hx.1 hy.1,fun A=>by rw [map_add,hx.2,hy.2]⟩
  smul_mem' a v h:=⟨(block n).smul_mem a h.1,fun A=>by rw [map_smul,h.2]⟩
instance (n:Pin.Color):FiniteDimensional ℂ (fixedBlock n):=by
  have inc:fixedBlock n≤block n:=fun _ h=>h.1
  let f:fixedBlock n→ₗ[ℂ]block n:=(fixedBlock n).subtype.codRestrict _ (fun x=>inc x.property)
  exact FiniteDimensional.of_injective f (fun x y h=>Subtype.ext (congrArg (fun z:block n=>z.val) h))
def project (n:Pin.Color):SpinChart.fixed→L[ℂ]fixedBlock n:=(fixedBlock n).orthogonalProjectionOnto
theorem projected_little (n:Pin.Color) (A:Little n) (x:SpinChart.fixed):project n (gauss A.val x)=project n x:=by
  apply ext_inner_left ℂ;intro w
  rw [project,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have f:gauss A.val w.val=w.val:=w.property.2 A
  simpa only [f] using (gauss A.val).inner_map_map w.val x
#print axioms residual_factors
#print axioms projected_little
end LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
