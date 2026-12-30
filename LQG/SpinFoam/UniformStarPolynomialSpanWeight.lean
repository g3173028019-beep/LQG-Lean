import Std.Tactic

/-! Algebraic collapse of the exact two-modulus metric at the
positive-radius limit, and the physical polynomial power ledger.
The coherent symbol L2 convergence is the previous full noncompact
crossing result, used analytically rather than assumed in Lean. -/
namespace LQG.SpinFoam.UniformStarPolynomialSpanWeight
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- l=L/2, r*l=b, V=l*w, d=l*lambda and U²=r²-V². -/
theorem scaled_area (a b r l w lambda U2:K)
    (hr:r*l=b) (hu:U2=r^2-l^2*w^2)
    (h:a^2=l^4*w^2+U2*l^2*(lambda^2+w^2)) :
    a^2=b^2*(lambda^2+w^2)+l^4*w^2*(1-lambda^2-w^2) := by
  have q:(r*l)^2=b^2:=by rw [hr]
  grind only

/-- In the acute branch h*x=(V/R)^2<1/2, so the scaled transverse
square x=(V/l)^2 is bounded as l tends to zero. -/
theorem bounded_transverse (k lambda h x:K)
    (hx:0≤x) (hh:0≤h) (hA:h*x≤1/2) (hl:lambda^2≤1)
    (hl0:0≤lambda^2)
    (e:k^2=lambda^2+x+h*x*(1-lambda^2-x)) : x/2≤k^2 := by
  have p:=OrderedRing.mul_le_mul_of_nonneg_left
    (show 1/2≤1-h*x by grind) hx
  have q:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hh hx)
    (show 0≤1-lambda^2 by grind)
  have z:k^2=lambda^2+x*(1-h*x)+h*x*(1-lambda^2):=by grind only
  grind only

/-- Twelve full crossing overlaps of order J^-21/4 and the actual
half face weights of order J^15 give the original full coefficient
of order J^-96. The true exterior Gram packs sqrt(J) such tests. -/
theorem polynomial_ledger :
    12*21-4*15=4*48 ∧ 2*48=96 ∧
    2*(2*96)-1=383 ∧ 383-2=381 := by decide

#print axioms scaled_area
#print axioms bounded_transverse
end LQG.SpinFoam.UniformStarPolynomialSpanWeight
