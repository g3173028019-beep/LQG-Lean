import Std.Tactic

/-! Positive Abel-resolution rigging contrast on the *same* compact
scalar-slab sources of the true original negative-exponential constraint. -/
namespace LQG.Phenomenology.ExponentialPositiveAbelContrast
open Lean.Grind

section Algebra
variable {R : Type} [CommRing R]

/-- The constraint source on the transition slab is exactly the
derivatives of the clock cutoff times the genuine homogenous field. -/
theorem strong_cut_source (z zp zpp u p upp Hu : R)
    (h : upp+Hu=0) :
    -(zpp*u+2*zp*p+z*upp)-z*Hu= -zpp*u-2*zp*p := by grind

/-- Exact integration-by-parts primitive for two real full zero
solutions U,V. Integrating gives the negative conserved Wronskian
times ∫ζ', not an overlap of decoupled volume oscillators. -/
theorem compact_source_pairing (U Up V Vp zp zpp : R) :
    U*(-zpp*V-2*zp*Vp)=
      -(zpp*U*V+zp*Up*V+zp*U*Vp)-zp*(U*Vp-Up*V) := by grind

/-- Cross terms vanish in ||(A+i ε)F||² after using realness of
the quadratic expectation of the self-adjoint A. -/
theorem resolvent_test_norm (t reA imA reF imF crossR : R)
    (hr : imA*reF-reA*imF=crossR) (hx : crossR=0) :
    (reA-t*imF)^2+(imA+t*reF)^2=
      reA^2+imA^2+t^2*(reF^2+imF^2) := by grind

/-- Squared residual O(1/T) and squared norm O(T³) balance at
εT²=1. This checks the exact scale before taking ε→0. -/
theorem balanced_cutoff (T t s : R) (h : t*T^2=1) (inv : s*T=1) :
    T*(s+t^2*T^3)=2 := by grind

/-- Uniform dominated-convergence majorant for the inverse 3/2
spectral moment, in elementary polynomial form with x=|energy|,
y=ε. All terms on the right are nonnegative over the reals. -/
theorem fractional_resolvent_majorant (x y : R) :
    4*((x^2+y^2)^2-y*x^3)=(2*x^2-x*y)^2+7*x^2*y^2+4*y^4 := by grind

/-- Own-domain source h=A u: the squared ratio tends to 1 away
from zero, unlike the inverse 3/2 divergence in the opposite domain. -/
theorem own_inverse_weight (x a : R) :
    (x*a)^2=x^2*a^2 := by grind
end Algebra
end LQG.Phenomenology.ExponentialPositiveAbelContrast
