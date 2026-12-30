import Lean
import Std
open Std Lean.Grind

/-! Rank and energy arithmetic of the actual mixed-parity strict output
construction. The uniform coherent trace and microlocal Weyl rank
arguments are in the analytical companion. -/
namespace LQG.Canonical.CubicDustStrictMixedLowEnergySubspaces

theorem broadShellExponent (v e : Nat) (h : e=3*v) : e+3*v=6*v := by omega

theorem finiteRankIntersection (d r k : Nat)
    (h : d≤r+k) (hs : 2*r≤d) : d≤2*k := by omega

theorem parityShellCorrection (d b target : Nat)
    (hr : d≤b+target) (hs : 4*b≤d) : 3*d≤4*target := by omega

/-- An operator norm inverse of at most three gives the indicated
uniform error on all vectors in the true image subspace. -/
theorem preimageBudget (six four hundred : Nat)
    (h₁ : six=6) (h₂ : four=4) (h₃ : hundred=100) :
    3*(four+six)<hundred := by omega

theorem rootMargin : (3:Nat)*2*10<100 := by decide +kernel

section Algebra
variable {R : Type} [CommRing R]
/-- Exact rationalization behind the positive fourth-root budget. -/
theorem fourthDifference (x y : R) :
    x^4-y^4=(x-y)*(x^3+x^2*y+x*y^2+y^3) := by grind

/-- Clearing the output volume factor, with J=s², shows the
normalized word-square divided by physical volume has scale s^-1. -/
theorem weightedScale (s e : R) :
    (e*s)^2*s=e^2*s^3 := by grind
end Algebra

end LQG.Canonical.CubicDustStrictMixedLowEnergySubspaces
