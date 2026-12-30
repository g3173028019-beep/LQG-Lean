import LQG.SpinFoam.SaturatedNormalization

/-! Every nonempty real-saturated locus for fixed unit Lorentzian boundary
spinors escapes *every* compact subset of gauge-fixed node frames, even
though a nondegenerate geometric stationary orbit is isolated there.
The physical frames are honest SL₂(ℂ) matrices and every projective ray
is nonzero; infinity is not an added boundary point. -/
namespace LQG.SpinFoam.SaturatedFrameVariety
open Complex MvPolynomial Set Matrix Metric
noncomputable section
theorem roots_escape(ξ η:B)(u:V→ℂ)(root:∀j,eval u (eqn ξ η j)=0)(R:ℝ):
    ∃v:V→ℂ, R<‖v‖ ∧ ∀j,eval v (eqn ξ η j)=0:=by
  obtain ⟨f,sur⟩:=polynomial_onto ξ η u root
  obtain ⟨C,bd⟩:=(isCompact_closedBall (0:V→ℂ) R).exists_bound_of_continuousOn f.continuous_eval.continuousOn
  obtain ⟨v,vr,vf⟩:=sur ((|C|+1:ℝ):ℂ)
  refine ⟨v,?_,vr⟩;by_contra! small
  have here:v∈closedBall (0:V→ℂ) R:=by simpa [mem_closedBall] using small
  have h:=bd v here;rw [vf,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
  linarith [le_abs_self C]
theorem physical_escape(ξ η:B)(ux:∀e,sizeSq (ξ e)=1)(uy:∀e,sizeSq (η e)=1)(T:Tet→Frame)(anchor:T 0=1)(sat:saturated T ξ η)(R:ℝ):
    ∃F:Tet→Frame,F 0=1 ∧ R<‖coords F‖ ∧ saturated F ξ η:=by
  obtain ⟨v,far,vr⟩:=roots_escape ξ η _ ((physical_iff T anchor ξ η ux uy).mp sat) R
  obtain ⟨F,h0,hv,hS⟩:=(roots_exact ξ η ux uy v).1 vr
  exact ⟨F,h0,hv ▸ far,hS⟩
theorem coords_continuous:Continuous coords:=by
  apply continuous_pi;intro a
  rcases a with ⟨i,r,c⟩
  have e(j k:Fin 2):Continuous (fun T:Tet→Frame=>(T i.succ).val j k):=
    (continuous_apply k).comp (Matrix.SpecialLinearGroup.continuous_apply _ (continuous_apply i.succ) j)
  change Continuous (fun T:Tet→Frame=>(T i.succ).val.adjugate.conjTranspose r c)
  fin_cases r <;>fin_cases c <;>simp [Matrix.adjugate_fin_two,Matrix.conjTranspose_apply] <;>fun_prop (disch:=aesop)
theorem outside_compact(ξ η:B)(ux:∀e,sizeSq (ξ e)=1)(uy:∀e,sizeSq (η e)=1)(T:Tet→Frame)(anchor:T 0=1)(sat:saturated T ξ η){K:Set (Tet→Frame)}(hk:IsCompact K):
    ∃F:Tet→Frame,F 0=1 ∧ F∉K ∧ saturated F ξ η:=by
  obtain ⟨R,bd⟩:=hk.exists_bound_of_continuousOn coords_continuous.continuousOn
  obtain ⟨F,h0,hf,hS⟩:=physical_escape ξ η ux uy T anchor sat R
  exact ⟨F,h0,fun fk=>(hf.not_ge (bd F fk)),hS⟩
#print axioms roots_escape
#print axioms outside_compact
end
end LQG.SpinFoam.SaturatedFrameVariety
