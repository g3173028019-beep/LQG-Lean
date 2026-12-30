import LQG.SpinFoam.UnregulatedKernelIBP
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Uniformly resolving the moving annuli around a stationary point. The
apparently singular directional gradient ∂ᵥK(r y)/r extends C∞ through
r=0 by an ordinary segment integral of d(∂ᵥK). Both the scaled gradient
and its value at r=0 are derived, not provided as asymptotic hypotheses. -/
namespace LQG.SpinFoam.KernelIBP
open Complex Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
def tgrad(f:E→ℂ)(v:E)(k:ℝ×E)(t:ℝ):ℂ:=fderiv ℝ (dir f v) (t • (k.1 • k.2)) k.2
def radialGrad (f:E→ℂ)(v:E)(k:ℝ×E):ℂ:=∫t in (0:ℝ)..1,tgrad f v k t
theorem joint_tgrad{f:E→ℂ}(s:ContDiff ℝ ∞ f)(v:E):ContDiff ℝ ∞ (Function.uncurry (tgrad f v)):=by
  have gd:ContDiff ℝ ∞ (dir f v):=(s.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have dt:ContDiff ℝ ∞ (fderiv ℝ (dir f v)):=gd.fderiv_right (by simp)
  exact (dt.comp (contDiff_snd.smul ((contDiff_fst.comp contDiff_fst).smul (contDiff_snd.comp contDiff_fst)))).clm_apply (contDiff_snd.comp contDiff_fst)
theorem smooth_radialGrad{f:E→ℂ}(s:ContDiff ℝ ∞ f)(v:E):ContDiff ℝ ∞ (radialGrad f v):=by
  have J:= (joint_tgrad s v).parametric_integral (μ:=(volume:Measure ℝ)) (k:=Set.Icc 0 1) (s₀:=Set.Ioc 0 1) isCompact_Icc Ioc_subset_Icc_self (by simp)
  unfold radialGrad
  simp only [intervalIntegral.integral_of_le zero_le_one];exact J
private theorem segment_FTC{g:ℝ→ℂ}{u:ℝ→ℂ}(r:ℝ)(D:∀t,HasDerivAt g (r • u t) t)(C:Continuous u):
    g 1-g 0=r • ∫t in (0:ℝ)..1,u t:=by
  have G:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=g) (f':=fun t=>r • u t) (a:=(0:ℝ)) (b:=1) (fun t _=>D t) ((C.const_smul r).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at G;exact G.symm

private theorem line_slope{g:E→ℂ}(s:Differentiable ℝ g)(r:ℝ)(y:E)(t:ℝ):
    HasDerivAt (fun u:ℝ=>g (u • (r • y))) (r • fderiv ℝ g (t • (r • y)) y) t:=by
  have lin:HasDerivAt (fun u:ℝ=>u • (r • y)) (r • y) t:=by simpa using! (hasDerivAt_id' t).smul_const (r • y)
  have D:HasDerivAt (fun u:ℝ=>g (u • (r • y))) (fderiv ℝ g (t • (r • y)) (r • y)) t:=(s _).hasFDerivAt.comp_hasDerivAt t lin
  rwa [map_smul] at D

attribute [local irreducible] dir tgrad in
theorem scaled_gradient{f:E→ℂ}(s:ContDiff ℝ ∞ f)(v y:E)(r:ℝ):
    dir f v (r • y) - dir f v 0 = r • radialGrad f v (r,y):=by
  have D(t:ℝ):HasDerivAt (fun u:ℝ=>dir f v (u • (r • y))) (r • tgrad f v (r,y) t) t:=by
    unfold tgrad
    have gd:ContDiff ℝ ∞ (dir f v):=by unfold dir;exact (s.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
    exact line_slope (gd.differentiable (by simp)) r y t
  have C:Continuous (fun t:ℝ=> tgrad f v (r,y) t):=(joint_tgrad s v).continuous.comp (continuous_const.prodMk continuous_id)
  have D' := segment_FTC (g:=fun u:ℝ=>dir f v (u • (r • y))) (u:=fun t:ℝ=>tgrad f v (r,y) t) r D C
  simpa only [one_smul,zero_smul,radialGrad] using D'
theorem radialGrad_at_zero(f:E→ℂ)(v y:E):radialGrad f v (0,y)=fderiv ℝ (dir f v) 0 y:=by
  simp [radialGrad,tgrad]
theorem scaled_direction{f:E→ℂ}(s:ContDiff ℝ ∞ f)(h:fderiv ℝ f 0=0)(r:ℝ)(y v:E):
    dir (fun z=>f (r • z)) v y=(r^2:ℝ) • radialGrad f v (r,y):=by
  let L:E→L[ℝ] E:=r • ContinuousLinearMap.id ℝ E
  have dv:=((s.differentiable (by simp) (L y)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have J:dir f v (r • y)=r • radialGrad f v (r,y):=by
    have zero:dir f v 0=0:=by simp [dir,h]
    simpa only [zero,sub_zero] using scaled_gradient s v y r
  calc _=fderiv ℝ f (r • y) (r • v):=by change fderiv ℝ (f ∘ L) y v=_;rw [dv];rfl
       _=r • dir f v (r • y):=map_smul _ _ _
       _= _:=by rw [J,smul_smul,pow_two]
#print axioms smooth_radialGrad
#print axioms scaled_direction
end
end LQG.SpinFoam.KernelIBP
