import LQG.SpinFoam.GrowingMatchedEquatorReturn

/- Finite counting exponents for bounded residual colors in the actual
   matched-equator band; the all-cost rectangular carrier bounds are
   independent analytic estimates in the companion. -/
namespace LQG.SpinFoam.MatchedBoundedResidual
open LQG.SpinFoam.GrowingMatchedEquatorReturn

theorem residualAndMatchingCounts :
    matched.length=12 ∧ unmatched.length=24 ∧ nodes.length=14 ∧ allFaces.length=24 :=
  by decide +kernel

/-- Four spectator resolution dimensions per vertex, unmatched side
    tag counts, exterior half weights, independent radial offsets,
    radial weight comparison and cap spin/tag support counts. -/
theorem conservativeResidualExponent :
    4*24+24+24+13+14+36+24=231 := by decide

theorem macroExponent :
    24*5/2=60 ∧ 60-12=48 ∧ 60-14=46 := by decide

#print axioms residualAndMatchingCounts
end LQG.SpinFoam.MatchedBoundedResidual
