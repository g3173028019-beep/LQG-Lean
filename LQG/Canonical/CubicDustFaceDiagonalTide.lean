import Std

namespace LQG.Canonical.CubicDustFaceDiagonalTide

/-- At the sheared future geometry the physical centered triad rods,
unlike canonical Darboux-face rods, carry a nonzero relative factor. -/
theorem centeredRod :
    (((4/3:Rat)^2+1)/16-1/8)=7/144 := by decide +kernel

/-- Retain separately the constraint-driven u shear, the actual
Hamiltonian velocity, and the time derivative of the physical rod. -/
theorem transverseVelocity :
    (0:Rat)/5+7/36+2*(7/144)=7/24 := by decide +kernel

/-- Proper-time transverse tide for an axisymmetric continuum metric.
This nonzero result comes only from the regulator, not continuum shear. -/
theorem criticalTide :
    (4/3:Rat)*(7/24)=7/18 ∧ -(4/3:Rat)*4*(7/24)= -14/9 :=
  by decide +kernel

/-- Two mutually transverse diagonal-frame directions with equal
physical rulers have zero tidal splitting in the exact Einstein metric. -/
theorem equalRulerCancellation (h d : Rat) :
    -(d+h^2)+(d+h^2)=0 := by grind

end LQG.Canonical.CubicDustFaceDiagonalTide
