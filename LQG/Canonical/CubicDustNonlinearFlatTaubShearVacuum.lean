import Lean
import Std
open Std Lean.Grind

namespace LQG.Canonical.CubicDustNonlinearFlatTaubShearVacuum

section Ring
variable {R : Type} [CommRing R]

/-- The yz-independent standing TT shear gives an offdiagonal
xy Lorentz insertion with negative Cartesian determinant. -/
theorem shearCross (a : R) : (0: R)*0-a*a= -a^2 := by grind

/-- Clear 4β² in the true average quadratic source. -/
theorem exactTaubCancellation (b s σ : R)
    (h : 6*σ^2=(1+b)*s^2) : (1+b)*s^2-6*σ^2=0 := by grind

theorem varyingExpansion (b s σ z : R) :
    ((1+b)*s^2-6*(σ+z)^2) - ((1+b)*s^2-6*σ^2)
       = -12*σ*z-6*z^2 := by grind
end Ring

/-- Powers in twelfths for ε=t^(1/4), p-width=t^(1/3).
Subtract six twelfths for the fixed physical Planck conversion. -/
theorem resolvedQuantumPower :
    (3:Nat)+4=7 ∧ 7-6=1 ∧ 4-3=1 ∧ 2*7-12=2 := by decide +kernel

#print axioms shearCross
#print axioms exactTaubCancellation
#print axioms varyingExpansion
end LQG.Canonical.CubicDustNonlinearFlatTaubShearVacuum
