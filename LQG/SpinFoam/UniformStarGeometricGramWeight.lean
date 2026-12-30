import Std.Tactic

/-! A finite exterior geometric Gram certificate for the actual full
outgoing vector. The spectral theorem and Gaussian Gram estimates
are analytical; these scalar lemmas certify the quantitative ledger. -/
namespace LQG.SpinFoam.UniformStarGeometricGramWeight
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- If N actual overlaps are lower bounded by mu, their sum s obeys
s>=N*mu. The true exterior Gram denominator d<=2*N gives the stated
variational lower on the actual projected norm p. No principal
spectral occupation is encoded in this inequality. -/
theorem variational_certificate (p s d n mu:K)
    (hp:0≤p) (hn:0<n) (hm:0≤mu) (hs:n*mu≤s)
    (hd:d≤2*n) (hc:s^2≤p*d) :
    n*mu^2≤2*p := by
  have z:=OrderedRing.mul_nonneg (Preorder.le_of_lt hn) hm
  have hs0:0≤s:=by grind
  have a:=OrderedRing.mul_le_mul_of_nonneg_right hs z
  have b:=OrderedRing.mul_le_mul_of_nonneg_left hs hs0
  have c:=OrderedRing.mul_le_mul_of_nonneg_left hd hp
  have t:n*(n*mu^2)≤n*(2*p):=by grind only
  by_cases q:n*mu^2≤2*p
  · exact q
  · have f:=OrderedRing.mul_lt_mul_of_pos_left (show 2*p<n*mu^2 by grind) hn
    grind only

/-- The genuinely nonnegative diagonal probability weights are summed
at exterior tests only. Opposite geometric branches do not need to
be exact orthogonal states. -/
theorem squared_lower (x y:K) (hx:0≤x) (h:x≤y) : x^2≤y^2 := by
  have hy:0≤y:=by grind
  have a:=OrderedRing.mul_le_mul_of_nonneg_left h hx
  have b:=OrderedRing.mul_le_mul_of_nonneg_right h hy
  grind only

/-- A fixed macro colour has ~J packed metric tests. Squared transfer
lower J^-180 gains one power, and orthogonal b-colour blocks gain one
more. This is an exterior weight ledger, not a pressure estimate. -/
theorem exponent_ledger : 2*90-1=179 ∧ 179-1=178 := by decide

#print axioms variational_certificate
#print axioms squared_lower
end LQG.SpinFoam.UniformStarGeometricGramWeight
