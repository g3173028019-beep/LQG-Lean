import Init
namespace LQG.Continuum.EPRLReggeNormalGramMoment
/-- Hyperboloid unit normals with velocities -15/424 and 15/256 stay subluminal. -/
theorem geometricFrame : 15^2 < 424^2 ∧ 15^2 < 256^2 := by decide
/-- Exact limiting square of their Lorentz Gram entry is below 1.01. -/
theorem boundedSquare :
    100*(424*256+15*15)^2 < 101*((424^2-15^2)*(256^2-15^2)) := by decide
/-- Factor from the sharp radial endpoint and the square Gram insertion. -/
theorem hardPrefactor : 576=4*144 := by decide
theorem abelPrefactor : 576=2*288 := by decide
end LQG.Continuum.EPRLReggeNormalGramMoment
