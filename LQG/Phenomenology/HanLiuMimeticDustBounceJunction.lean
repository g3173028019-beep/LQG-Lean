import Std

/-! Finite exact algebra for the ordinary homogeneous dust bounce
and the matching obstruction under the same physical mimetic clock
to the original regular Killing-symmetric Han-Liu exterior. -/
namespace LQG.Phenomenology.HanLiuMimeticDustBounceJunction
open Std Lean.Grind

theorem volume_squared_ode (a VB t : Rat) :
    (2*a*VB*t)*(2*a*VB*t)=4*a*VB*((VB+a*VB*t*t)-VB) := by grind

theorem flat_bounce_curvature_coefficients :
    (6:Rat)*(3/2)=9 ∧ 12*(3/2:Rat)^2=27 := by decide +kernel

theorem clock_matching (e tdot xdot : Rat)
    (he : e≠0)
    (ht : tdot=1)
    (hn : -1= -tdot*tdot+e*e*xdot*xdot) :
    xdot=0 := by grind

theorem extrinsic_mismatch (r nMinus nPlus : Rat)
    (hr : 0<r) (hn : 0<nMinus) (hp : nPlus=0) :
    r*nMinus≠r*nPlus := by
  have h : 0 < r*nMinus := OrderedRing.mul_pos hr hn
  rw [hp]
  grind

end LQG.Phenomenology.HanLiuMimeticDustBounceJunction
#print axioms LQG.Phenomenology.HanLiuMimeticDustBounceJunction.clock_matching
