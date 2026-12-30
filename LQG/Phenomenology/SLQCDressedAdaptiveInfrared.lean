import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SLQCDressedAdaptiveInfrared

/-!
Finite Wronskian and critical-tail coefficient identities. The actual
Bessel/Jost scaling, low-frequency transfer and finite infrared norms
are analytical in the companion note.
-/

section Field
variable {R : Type} [Field R]

/-- Canonical Wronskian after mu=a T and P=a² T'. -/
theorem canonical_wronskian_split (a ap t0 t1 p0 p1 : R) :
    (a*t0)*(ap*t1+a*p1)-(ap*t0+a*p0)*(a*t1)
      = a*a*(t0*p1-p0*t1) := by grind

/-- Left and right inward logarithmic modes enter the Wronskian
    with opposite signs and the two coefficients add. -/
theorem inward_wronskian_log (pL pR cL cR : R) :
    (pL*cL)*pR-pL*(-pR*cR)=pL*pR*(cL+cR) := by grind

/-- The two Hankel phases cancel, preserving the minus sign in
    the product of their limiting fluxes. -/
theorem hankel_flux_product_sign (I x y : R) (hi : I*I= -1) :
    (-I*x)*(-I*y)=-(x*y) := by grind

/-- Symmetric two-ended coefficient, cleared common denominator. -/
theorem symmetric_log_coefficient (C : R) :
    C*C+C*C=2*C*C := by grind

end Field

/-- IR phase space integrals with log² k finite: the powers of k are
    2 for the number and 3 for the energy, both greater than -1. -/
theorem infrared_phase_space_powers :
    (-1:Int)<2 ∧ (-1:Int)<3 := by decide +kernel

end LQG.Phenomenology.SLQCDressedAdaptiveInfrared
