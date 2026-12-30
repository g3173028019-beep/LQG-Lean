import Init.Grind
/-! Finite algebra of the time-integrated nonlinear longitudinal metric
constraint in polarized vacuum Gowdy. Hankel and probability bounds
are proved analytically in the companion note. -/
namespace LQG.Continuum.GowdyMetricClockNoise
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- x d/dx of x²(u²+v²)-xuv, when x u'=-xv and x v'=xu-v.
It integrates the true metric constraint pair-creation coefficient. -/
theorem pair_primitive (x u v : R) :
    2*x^2*(u^2+v^2) + x^2*(2*u*(-x*v)+2*v*(x*u-v))
      - x*u*v - x*((-x*v)*v+u*(x*u-v))
      = x^2*(u^2+v^2) := by grind

/-- u,v are integrals of squared real and imaginary oscillator functions;
w is their cross integral, across both terms of the metric constraint. -/
theorem squeezing_gap (u v w : R) :
    (u+v)^2-((u-v)^2+(2*w)^2)=4*(u*v-w^2) := by grind

/-- Each real-mode Wick quadratic has vacuum variance 2|B|²;
cosine and sine both enter, and the spatial mean contributes 1/(2π). -/
theorem prefactor : (4*(1/4)^2/(2^2):Rat)=1/16 := by decide +kernel

/-- Summing the cosine/sine sectors gives a gauge-invariant real quadratic
after a common origin rotation in its position and momentum variables. -/
theorem paired_invariance (c s p q u v : R) :
    (c*p+s*q)*(c*u+s*v)+(-s*p+c*q)*(-s*u+c*v)=
      (c^2+s^2)*(p*u+q*v) := by grind
#print axioms pair_primitive
#print axioms squeezing_gap
end LQG.Continuum.GowdyMetricClockNoise
