import LQG.Phenomenology.ThiemannQuantumHolonomy

/-! # Conjugation of the ordered holonomy operator to the matching problem
The smooth generator y=cot b, then y=−γ sin x (inside) or
y=−γ cosh(x−π/2) (right outside), turns the complete operator, including
its drift, into the two opposite flat second derivatives. This also
identifies the geometric origin of the nonsmooth interface chart. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.FlatFLRW Filter
open scoped Topology
noncomputable section

def cheb (M:Model)(F:ℝ→ℝ)(y:ℝ):ℝ:=(M.γ^2-y^2)*deriv (deriv F) y - y*deriv F y
def innerY (M:Model)(x:ℝ):ℝ:= -M.γ*Real.sin x
def outerY (M:Model)(x:ℝ):ℝ:= -M.γ*Real.cosh (x-wall)

theorem two_jet {u up F:ℝ→ℝ}{x upp:ℝ}
    (hu:∀ᶠ z in 𝓝 x,HasDerivAt u (up z) z)(hu2:HasDerivAt up upp x)
    (hF:Differentiable ℝ F)(hF2:DifferentiableAt ℝ (deriv F) (u x)):
    HasDerivAt (deriv (F ∘ u)) (deriv (deriv F) (u x)*(up x)^2+deriv F (u x)*upp) x:=by
  have d:HasDerivAt u (up x) x:=hu.self_of_nhds
  have H:=((hF2.hasDerivAt.comp x d).mul hu2)
  apply (H.congr_deriv (by dsimp;ring)).congr_of_eventuallyEq
  filter_upwards [hu] with z hz
  exact ((hF (u z)).hasDerivAt.comp z hz).deriv

theorem holonomy_to_cheb (M:Model)(F:ℝ→ℝ)(hF:Differentiable ℝ F){b:ℝ}
    (hb:Real.sin b≠0)(hF2:DifferentiableAt ℝ (deriv F) (Real.cot b)):
    holonomyOp M (F ∘ Real.cot) b=cheb M F (Real.cot b):=by
  have d:∀ᶠ z in 𝓝 b,HasDerivAt Real.cot (cotSlope z) z:=
    (Real.continuous_sin.continuousAt.eventually_ne hb).mono (fun _ h=>d_cot h)
  have t:=two_jet d (dd_cot hb) hF hF2
  rw [op_expands _ _ _ t.differentiableAt,t.deriv,((hF _).hasDerivAt.comp b (d_cot hb)).deriv]
  unfold cheb
  have H:=y_symbol M hb
  linear_combination (deriv (deriv F) (Real.cot b))*H.1+(deriv F (Real.cot b))*H.2

theorem cheb_inside (M:Model)(F:ℝ→ℝ)(hF:Differentiable ℝ F)(x:ℝ)
    (hF2:DifferentiableAt ℝ (deriv F) (innerY M x)):
    deriv (deriv (F ∘ innerY M)) x=cheb M F (innerY M x):=by
  have t:=two_jet (Eventually.of_forall (fun z=> (Real.hasDerivAt_sin z).const_mul (-M.γ)))
    ((Real.hasDerivAt_cos x).const_mul (-M.γ)) hF hF2
  unfold innerY;rw [t.deriv];unfold cheb
  linear_combination (M.γ^2*deriv (deriv F) (-M.γ*Real.sin x))*(Real.sin_sq_add_cos_sq x)

theorem cheb_outside (M:Model)(F:ℝ→ℝ)(hF:Differentiable ℝ F)(x:ℝ)
    (hF2:DifferentiableAt ℝ (deriv F) (outerY M x)):
    -deriv (deriv (F ∘ outerY M)) x=cheb M F (outerY M x):=by
  have h(z:ℝ):HasDerivAt (fun y:ℝ=>y-wall) 1 z:=(hasDerivAt_id z).sub_const wall
  have d(z:ℝ):HasDerivAt (outerY M) (-M.γ*Real.sinh (z-wall)) z:=by
    unfold outerY;simpa only [mul_one] using ((h z).cosh.const_mul (-M.γ))
  have d2:HasDerivAt (fun z=> -M.γ*Real.sinh (z-wall)) (-M.γ*Real.cosh (x-wall)) x:=by
    simpa using ((h x).sinh.const_mul (-M.γ))
  rw [(two_jet (Eventually.of_forall d) d2 hF hF2).deriv]
  unfold cheb outerY
  linear_combination (M.γ^2*deriv (deriv F) (-M.γ*Real.cosh (x-wall)))*(Real.cosh_sq_sub_sinh_sq (x-wall))

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.holonomy_to_cheb
#print axioms LQG.Phenomenology.ThiemannQuantum.cheb_outside
