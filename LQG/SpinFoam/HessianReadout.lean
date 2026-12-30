import LQG.SpinFoam.HessianContact
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! A component of the real Fréchet Hessian of a complex action can be
measured with two independent physical directions. This identifies phase
covector tests and directional attenuations with entries of one bilinear
Hessian, without differentiating an equality known only at the point. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Filter Finset
open scoped Topology BigOperators
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

abbrev hessian (F:E→ℂ):E→L[ℝ] E→L[ℝ] ℂ:=fderiv ℝ (fderiv ℝ F) 0

theorem line_derivative (v:E)(t:ℝ):HasDerivAt (fun s:ℝ=>s • v) v t:=by simpa using! (hasDerivAt_id' t).smul_const v
theorem translate_derivative(x p:E):HasDerivAt (fun s:ℝ=>x+s • p) p 0:=by simpa using! (line_derivative p 0).const_add x
set_option maxHeartbeats 500000 in
theorem slope_readout{F:E→ℂ}{x:E}(D:DifferentiableAt ℝ F x)(p:E):
    deriv (fun s:ℝ=>F (x+s • p)) 0=fderiv ℝ F x p:=by
  have d:DifferentiableAt ℝ F (x+(0:ℝ) • p):=by simpa only [zero_smul,add_zero] using D
  have M:HasDerivAt (fun s:ℝ=>F (x+s • p)) (fderiv ℝ F (x+(0:ℝ) • p) p) 0:=
     d.hasFDerivAt.comp_hasDerivAt 0 (translate_derivative x p)
  simp only [zero_smul,add_zero] at M
  exact M.deriv

theorem component_tangent {F:E→ℂ}(D:ContDiffAt ℝ 2 F 0)(v p:E)(L:ℂ→L[ℝ] ℝ):
    HasDerivAt (fun t:ℝ=>L (fderiv ℝ F (t • v) p)) (L (hessian F v p)) 0:=by
  have F1:ContDiffAt ℝ 1 (fderiv ℝ F) 0:=D.fderiv_right (by decide)
  have G:=((by simpa only [zero_smul] using F1.differentiableAt_one.hasFDerivAt : HasFDerivAt (fderiv ℝ F) (hessian F) ((0:ℝ) • v))).comp_hasDerivAt 0 (line_derivative v 0)
  apply L.hasFDerivAt.comp_hasDerivAt 0
  simpa only [map_zero,add_zero,Function.comp_apply] using! G.clm_apply (hasDerivAt_const 0 p)
theorem component_mixed {F:E→ℂ}(D:ContDiffAt ℝ 2 F 0)(v p:E)(L:ℂ→L[ℝ] ℝ):
   deriv (fun t:ℝ=>L (deriv (fun s:ℝ=>F (t • v+s • p)) 0)) 0=L (hessian F v p):=by
  have T:Tendsto (fun t:ℝ=>t • v) (𝓝 0) (𝓝 0):=by simpa using (line_derivative v 0).continuousAt.tendsto
  have S:∀ᶠ t:ℝ in 𝓝 0,DifferentiableAt ℝ F (t • v):=(T.eventually (D.eventually (by decide))).mono (fun _ b=>b.differentiableAt (by decide))
  apply Filter.EventuallyEq.deriv_eq _ |>.trans (component_tangent D v p L).deriv
  filter_upwards [S] with t ht;rw [slope_readout ht]
theorem component_diagonal {F:E→ℂ}(D:ContDiffAt ℝ 2 F 0)(v:E)(L:ℂ→L[ℝ] ℝ):
   deriv (deriv (fun t:ℝ=>L (F (t • v)))) 0 = L (hessian F v v):=by
  have T:Tendsto (fun t:ℝ=>t • v) (𝓝 0) (𝓝 0):=by simpa using (line_derivative v 0).continuousAt.tendsto
  apply Filter.EventuallyEq.deriv_eq _ |>.trans (component_tangent D v v L).deriv
  filter_upwards [T.eventually (D.eventually (by decide))] with t ht
  exact (L.hasFDerivAt.comp_hasDerivAt t ((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (line_derivative v t))).deriv

theorem hessian_finite_sum {ι:Type*}[Fintype ι](F:ι→E→ℂ)(D:∀i,ContDiffAt ℝ 2 (F i) 0)(v p:E):
    hessian (fun x=>∑i,F i x) v p=∑i,hessian (F i) v p:=by
  classical
  have eq:fderiv ℝ (fun x=>∑i,F i x)=ᶠ[𝓝 (0:E)] (fun x=>∑i,fderiv ℝ (F i) x):=by
    have A:∀ᶠ x:E in 𝓝 0,∀i,ContDiffAt ℝ 2 (F i) x:=Filter.eventually_all.2 (fun i=>(D i).eventually (by decide))
    filter_upwards [A] with x hx;exact fderiv_fun_sum (fun i _=>(hx i).differentiableAt (by decide))
  have e:=eq.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_fun_sum (fun i _=>((D i).fderiv_right (m:=1) (by decide)).differentiableAt_one)] at e
  unfold hessian;rw [e];simp

#print axioms component_diagonal
#print axioms component_mixed
#print axioms hessian_finite_sum
end
end LQG.SpinFoam.GroupHessian
