import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.AWEFullSectorEssentialSpectrum

/-! Finite exact indefinite symbol and half-line Jacobi identities.
Full direct-integral domain and spectral results are analytic. -/

section Field
variable {R:Type} [Field R]

def flatSymbol (q x y:R) : R :=
    3*q^2+2*q*x+2*q*y+x*y

/-- Every real scalar value occurs in the indefinite flat polynomial. -/
theorem flat_symbol_range (lam:R) : flatSymbol 0 1 lam=lam := by
  simp only [flatSymbol]
  grind

/-- The actual single-wall tangential product minus normal square has
the same full real range with positive normal wave number fixed to 1. -/
theorem wall_symbol_range (lam:R) : (1:R)*(lam+1)-1^2=lam := by grind

/-- Two scalar rows determine the same next value if the shared
Jacobi hopping coefficient is nonzero. -/
theorem recursion_unique (a x y:R) (ha:a≠0)
    (h:a*x=a*y) : x=y := by
  have h' : a*(x-y)=0 := by grind
  have hi := Field.mul_inv_cancel ha
  have h'' := congrArg (fun t : R => t*a⁻¹) h'
  grind

end Field

end LQG.Phenomenology.AWEFullSectorEssentialSpectrum
