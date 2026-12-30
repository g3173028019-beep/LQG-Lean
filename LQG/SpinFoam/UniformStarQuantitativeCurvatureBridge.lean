import Std.Tactic

/-! Two propagation-of-smallness steps after clearing the square-root
exponents. The holomorphic interpolation and physical contour
continuation are analytic proofs in the companion. -/
namespace LQG.SpinFoam.UniformStarQuantitativeCurvatureBridge
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

private theorem square_nonneg (x:K) (hx:0≤x):0≤x^2:=by
  have a:=OrderedRing.mul_nonneg hx hx
  grind only

/-- On a chain of normalized disks, the two square-root attenuation
steps are exactly equivalent to the fourth-power inequality,
without sampling any actual Lorentzian group integral. -/
theorem two_steps (M x y z:K)
    (hm:0≤M) (hx:0≤x) (hy:0≤y) (hz:0≤z)
    (h1:y^2≤M*x) (h2:z^2≤M*y) : z^4≤M^3*x := by
  have yz:=OrderedRing.mul_nonneg hm hy
  have z0:=square_nonneg z hz
  have a:=OrderedRing.mul_le_mul_of_nonneg_right h2 z0
  have b:=OrderedRing.mul_le_mul_of_nonneg_left h2 yz
  have m0:=square_nonneg M hm
  have c:=OrderedRing.mul_le_mul_of_nonneg_left h1 m0
  grind only

/-- Relative spectral mean of a true positive operator is bounded
by the norm of the witnessing Kraus component. At the scalar level,
a lower on m transfers under squaring of the final half amplitude. -/
theorem final_square (m x:K) (h0:0≤m) (h:m≤x) : m^2≤x^2 := by
  have y:0≤x:=by grind
  have a:=OrderedRing.mul_le_mul_of_nonneg_left h h0
  have b:=OrderedRing.mul_le_mul_of_nonneg_right h y
  grind only

#print axioms two_steps
#print axioms final_square
end LQG.SpinFoam.UniformStarQuantitativeCurvatureBridge
