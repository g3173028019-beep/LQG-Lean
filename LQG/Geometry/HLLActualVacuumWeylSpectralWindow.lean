import Lean

/-! Algebra for the real CMC conformal-vacuum seed and its independent
local Weyl tensor response, including the unapproximated positive-frequency
minor. The source band, pure-state family and Einstein development are analytic. -/
namespace LQG.Geometry.HLLActualVacuumWeylSpectralWindow

/-- Kasner rates (-2,3,6)/7 have trace one and squared norm one. -/
theorem kasnerSeed : (-2+3+6 : Int)=7 ∧ (-2:Int)^2+3^2+6^2=7^2 := by decide

/-- At fixed q replacing K by K+cI preserves the momentum constraint at
constant c, and its scalar constraint residual is 4τc+6c². -/
theorem positiveClockShift (a b d c : Int) :
    (a+b+d+3*c)^2-((a+c)^2+(b+c)^2+(d+c)^2)-
    ((a+b+d)^2-(a^2+b^2+d^2))=4*(a+b+d)*c+6*c^2 := by grind

/-- Lichnerowicz mass: 7||Σ||²+10τ²/3 = 8τ² where 3||Σ||²=2τ². -/
theorem conformalMass (t : Int) : 7*(2*t)+10*t = 3*(8*t) := by grind

/-- Exact first two diagonal electric responses: entries of the first
column have denominator 686(s+1), of the second 343(9s+1). This is the
actual cross-multiplied determinant, not the high-frequency approximation. -/
theorem electricMinor (s : Int) :
    98*((-3*(98*s+143))*(8*(49*(9*s)-1))-
    (-(49*s-104))*(-(343*(9*s)-33))) = -495*s*686*343*(s+1) := by grind

/-- Magnetic curl response for the three plus patterns, written over a
common positive denominator 98(s+1). d=(λ_b−λ_c) has numerator -3,8,-5. -/
theorem magneticFactors (s : Int) :
    98*(s+1)-(-3)^2=98*s+89 ∧
    98*(s+1)-8^2=2*(49*s+17) ∧
    98*(s+1)-(-5)^2=98*s+73 := by grind

/-- Off-diagonal electric modes have true multiplier τ−λ_b−λ_c=λ_a. -/
theorem crossMultipliers : ((7-3-6 : Int), (7-6-(-2) : Int), (7-(-2)-3 : Int)) = (-2,3,6) := by decide

end LQG.Geometry.HLLActualVacuumWeylSpectralWindow
