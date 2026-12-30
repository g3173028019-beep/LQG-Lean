import LQG.SpinFoam.IndependentAreaSaddle

/- Exact second-order rank witness for the two exceptional physical
   folded orientations of the original 24-cell free-edge geometry.
   The actual length derivatives and local nonlinear rank estimate
   are independently replayed and proved in the accompanying notes. -/
namespace LQG.SpinFoam.FreeEdgeFoldExclusion
open LQG.SpinFoam.IndependentAreaSaddle

def clearedTransverseMinor : Int :=
  det3 10926342105 22380125172 0
       (-2185268421) 0 (-17219845524)
       (-520302005) (-640441413) 404487085

theorem transverseMinor_exact :
    clearedTransverseMinor = 99798260120895137534802518400 := by decide

def clearedFoldSecondWitness : Int :=
  (-12415) * clearedTransverseMinor

theorem foldSecondWitness_exact :
    clearedFoldSecondWitness =
      (-1238995399400913132494573265936000) := by decide

theorem foldSecondWitness_nonzero : clearedFoldSecondWitness ≠ 0 := by decide

theorem signedFoldSecondWitness_nonzero :
    (-12415 : Int) * clearedTransverseMinor ≠ 0 ∧
       12415 * (-clearedTransverseMinor) ≠ 0 := by decide

theorem sourceSlopeSeparation : (30 : Int) - 2 * 11 = 8 := by decide

#print axioms foldSecondWitness_exact
#print axioms signedFoldSecondWitness_nonzero
end LQG.SpinFoam.FreeEdgeFoldExclusion
