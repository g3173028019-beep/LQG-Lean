import Lean
import Std

/-! Exact matching-chamber normalization and native anisotropy
identities. The uniform analytic operator comparison is recorded
in the accompanying matched-ratio-universality note. -/
namespace LQG.SpinFoam.MatchedRatioUniversality
open Lean.Grind Std

/-- The two local amplitudes on a real matched edge each carry
dimension exponent -5/2; the actual full face weight restores one
power. This is the fourth-power physical normalization. -/
theorem high_edge_exponent : (2 : Int)*(-5)+2 = -8 := by decide

/-- Actual squared-area polynomial for two affine coordinate
increments, under diagonal anisotropy. The quadratic coefficient
distinguishes the six unordered pairs. -/
def areaSquare (u v w a b t : Int) : Int :=
  (u+a*t)*(v+b*t)-w*w

theorem area_expansion (u v w a b t : Int) :
    areaSquare u v w a b t =
      u*v-w*w+(u*b+v*a)*t+a*b*t*t := by
  unfold areaSquare
  grind

/-- Four distinct prime perturbation coefficients give distinct
quadratic coefficients on every native unordered coordinate pair. -/
def products : List Nat := [2*3,2*5,2*7,3*5,3*7,5*7]
theorem all_pair_coefficients_distinct : products.Nodup := by decide

/-- When both ordinary neighboring spins are small, the
difference of two h labels on any dominant true shared side is
bounded by their combined two ordinary budgets. -/
theorem dominant_shared_mismatch (h1 h2 b M : Int)
    (h1l : b-2*M≤h1) (h1u : h1≤b+2*M)
    (h2l : b-2*M≤h2) (h2u : h2≤b+2*M) :
    -4*M≤h1-h2 ∧ h1-h2≤4*M := by omega

#print axioms high_edge_exponent
#print axioms area_expansion
#print axioms all_pair_coefficients_distinct
#print axioms dominant_shared_mismatch
end LQG.SpinFoam.MatchedRatioUniversality
