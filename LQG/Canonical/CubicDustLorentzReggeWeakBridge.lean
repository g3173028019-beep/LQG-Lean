import Lean
import Std
open Std Lean.Grind

/-! Finite algebra for the actual ADM normal/mixed Einstein variation
and the simultaneous signed-Regge/HLL second-order weak estimate.
The Fourier sampling estimate and full normalized source stencils
are the analytic companion. -/
namespace LQG.Canonical.CubicDustLorentzReggeWeakBridge

/-- Exact shell cardinality controlling H^2 aliasing in three
spatial dimensions, rather than a four-dimensional point sample. -/
theorem latticeShellCount (m : Int) :
    (2*m+1)^3-(2*m-1)^3 =24*m^2+2 := by grind

section Algebra
variable {R : Type} [CommRing R]

/-- Lapse and shift variation with the actual spacetime density
n times the spatial volume cancels the two inverse lapse factors. -/
theorem normalMixedDensity (n v Gnn GnX dN a b : R)
    (ha : n*a= -2*dN) (hb : n*b= -2) :
    n*v*(a*Gnn+b*GnX)= -2*v*(dN*Gnn+GnX) := by grind
end Algebra

/-- Two signed errors relative to the SAME smooth Einstein constraint
residual give a two-regulator direct consistency bound. -/
theorem combinedWeakError (x y z s t : Rat)
    (hx₁ : x-z≤s) (hx₂ : z-x≤s)
    (hy₁ : y-z≤t) (hy₂ : z-y≤t) :
    x-y≤s+t ∧ y-x≤s+t := by grind

#print axioms latticeShellCount
#print axioms normalMixedDensity
#print axioms combinedWeakError
end LQG.Canonical.CubicDustLorentzReggeWeakBridge
