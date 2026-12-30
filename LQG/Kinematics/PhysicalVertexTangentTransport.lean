import LQG.Kinematics.IntrinsicAnalyticLines
/-! First-jet obstruction regular ambient diffeomorphisms impose on actual
embedded analytic carriers. Compare Grot--Rovelli, gr-qc/9604010, §III;
Fairbairn--Rovelli, gr-qc/0403047, §2. No arbitrary projective transformation
is inserted as an extra assumption. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Tangents
open PL Set
set_option backward.isDefEq.respectTransparency false
abbrev derivative (F:Diff) (p:Point):Point→L[ℝ]Point:=fderiv ℝ F.val p
theorem derivative_injective (F:Diff) (p:Point):Function.Injective (derivative F p):=by
  have hf: DifferentiableAt ℝ F.val p:=(F.property.1 p (mem_univ _)).differentiableAt
  have hi:DifferentiableAt ℝ F.val.symm (F.val p):=(F.property.2 _ (mem_univ _)).differentiableAt
  have z:=fderiv_comp p hi hf
  rw [show F.val.symm ∘ F.val=id from funext F.val.symm_apply_apply,fderiv_id] at z
  intro v w e;have hv:=congrArg (fun M:Point→L[ℝ]Point=>M v) z
  have hw:=congrArg (fun M:Point→L[ℝ]Point=>M w) z
  simp only [ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply] at hv hw
  exact hv.trans ((congrArg (fderiv ℝ F.val.symm (F.val p)) e).trans hw.symm)
theorem transported (F:Diff) (j k:Chart) (h:image F j.line=k.line) (t:ℝ):
    ∃r:ℝ, derivative F (j.path t) (deriv j.path t)=r • deriv k.path (k.clock (F.val (j.path t))):=by
  let σ:=k.clock ∘ (F.val ∘ j.path)
  have same:F.val ∘ j.path=k.path ∘ σ:=by
    funext r
    have hx:F.val (j.path r)∈k.line.val:=h ▸ point_image F (c:=j.line) (mem_range_self r)
    obtain ⟨a,ha⟩:=hx
    change F.val (j.path r)=k.path (k.clock (F.val (j.path r)));rw [←ha,k.read]
  have analytic:AnalyticOnNhd ℝ σ univ:=k.analytic_clock.comp (F.property.1.comp j.analytic_path (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hj:=((j.analytic_path t (mem_univ _)).differentiableAt.hasDerivAt)
  have lhs:=((F.property.1 (j.path t) (mem_univ _)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hj
  have rhs:=((k.analytic_path (σ t) (mem_univ _)).differentiableAt.hasDerivAt).scomp t ((analytic t (mem_univ _)).differentiableAt.hasDerivAt)
  refine ⟨deriv σ t,?_⟩;rw [same] at lhs;exact lhs.unique rhs
#print axioms derivative_injective
#print axioms transported
end LQG.Kinematics.Graph.AnalyticLines.Tangents
