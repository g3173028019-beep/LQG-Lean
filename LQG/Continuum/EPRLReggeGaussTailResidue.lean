import Init
namespace LQG.Continuum.EPRLReggeGaussTailResidue
/-- Counts after orienting every long link from left tip via middle to right tip. -/
def capSigns : List Int := [1,1,1,-1,-1,-1,-1]
theorem sevenAndOdd : capSigns.length = 7 ∧ capSigns.sum = -1 := by decide
/-- Limiting compact section weights in units 1/12: 2,2,7/12,1,1. -/
def doubledNodeWeights : List Nat := [24,24,7,12,12]
theorem nodePrefactor :
    3*doubledNodeWeights.prod = 7*12^5 := by decide
theorem pairedCap : 2 * 2^7 = 256 := by decide
theorem projectedToCompactRatio : (256*3 : Nat) = 128*6 := by decide
end LQG.Continuum.EPRLReggeGaussTailResidue
