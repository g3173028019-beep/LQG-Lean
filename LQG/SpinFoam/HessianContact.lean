import LQG.SpinFoam.WedgeMixedHessian
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Coordinate transport of the physically tested Hessian blocks.
An individually maximal real log wedge is insensitive to which
second-order completion of a common group velocity is used. A mixed
probe is a first derivative of the normalized CP¹ covector, so its
variation likewise uses only the true first-order physical path. -/
namespace LQG.SpinFoam.GroupHessian
open Filter
open scoped Topology
noncomputable section
variable {E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]

theorem curve_second {g:ℝ→E}{f:E→F}{u:E}(dg:HasDerivAt g u 0)(hg:ContDiffAt ℝ 2 g 0)(hf:ContDiffAt ℝ 2 f (g 0)):
  deriv (deriv (fun t=>f (g t))) 0=
      (fderiv ℝ (fderiv ℝ f) (g 0) u) u+(fderiv ℝ f (g 0)) (deriv (deriv g) 0):=by
  have F1:ContDiffAt ℝ 1 (fderiv ℝ f) (g 0):=hf.fderiv_right (by decide)
  have G1:ContDiffAt ℝ 1 (deriv g) 0:=hg.derivWithin (by decide)
  have A:=(F1.differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0 dg).clm_apply G1.differentiableAt_one.hasDerivAt
  have eq:deriv (fun t=>f (g t)) =ᶠ[𝓝 0] (fun t=>(fderiv ℝ f (g t)) (deriv g t)):=by
    filter_upwards [dg.continuousAt.tendsto.eventually (hf.eventually (by decide)),hg.eventually (by decide)] with t ft gt
    exact (ft.differentiableAt (by decide) |>.hasFDerivAt.comp_hasDerivAt t (gt.differentiableAt (by decide)).hasDerivAt).deriv
  simpa [dg.deriv] using (A.congr_of_eventuallyEq eq).deriv

theorem peak_second_contact {f:E→ℝ}{g h:ℝ→E}{v:E}(x:g 0=h 0)(sg:ContDiffAt ℝ 2 g 0)(sh:ContDiffAt ℝ 2 h 0)
    (df:ContDiffAt ℝ 2 f (g 0))(peak:IsLocalMax f (g 0))(g1:HasDerivAt g v 0)(h1:HasDerivAt h v 0):
    deriv (deriv (fun t=>f (g t))) 0=deriv (deriv (fun t=>f (h t))) 0:=by
  rw [curve_second g1 sg df,curve_second h1 sh (x ▸ df),←x,peak.fderiv_eq_zero];simp

def phaseProbe {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](K:E→ℂ)(v:E)(x:E):ℝ:=
    ((fderiv ℝ K x v)/K x).im
theorem phase_probe_diff {K:E→ℂ}{x:E}(smooth:ContDiffAt ℝ 2 K x)(nz:K x≠0)(v:E):
    DifferentiableAt ℝ (phaseProbe K v) x:=by
  have S:ContDiffAt ℝ 1 (fderiv ℝ K) x:=smooth.fderiv_right (by decide)
  have num:DifferentiableAt ℝ (fun y=>fderiv ℝ K y v) x:=S.differentiableAt_one.clm_apply (differentiableAt_const v)
  have inv:DifferentiableAt ℝ (fun y=>(K y)⁻¹) x:=(smooth.differentiableAt (by decide)).inv nz
  simpa only [phaseProbe,div_eq_mul_inv,Function.comp_def,Pi.mul_apply,Complex.imCLM_apply] using! Complex.imCLM.differentiableAt.comp x (num.fun_mul inv)
theorem probe_contact {K:E→ℂ}{g h:ℝ→E}{v:E}(x:g 0=h 0)(smooth:ContDiffAt ℝ 2 K (g 0))(nz:K (g 0)≠0)
    (g1:HasDerivAt g v 0)(h1:HasDerivAt h v 0)(p:E):
    deriv (fun t=>phaseProbe K p (g t)) 0=deriv (fun t=>phaseProbe K p (h t)) 0:=by
  have A:=(phase_probe_diff smooth nz p).hasFDerivAt
  calc _=(fderiv ℝ (phaseProbe K p) (g 0)) v:=(A.comp_hasDerivAt 0 g1).deriv
       _=(fderiv ℝ (phaseProbe K p) (h 0)) v:=by rw [x]
       _=_:=((x ▸ A).comp_hasDerivAt 0 h1).deriv.symm

#print axioms peak_second_contact
#print axioms probe_contact
end
end LQG.SpinFoam.GroupHessian
