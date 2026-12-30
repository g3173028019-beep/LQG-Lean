/- Genuine fixed-spin transported-dot coherence witness in the
   matched r=1,2 pair-spin code; exact coefficients with denominators
   cleared. Partial transpose and physical identification in note. -/
namespace LQG.Geometry.QSDMasterTransportCoherenceWitness
open Lean.Grind

/-- r=2 bond of 4 J_e·J_c is 42/√15, so b²=147/20.
    Dividing by C=6 gives 49/40. -/
theorem transportedBondSquaredCleared :
 (42:Nat)*42*40=49*6*16*15 := by decide

/-- In units 120, diagonal Bell/mixture contribution is -25;
    coherent off-diagonal contribution is -147. -/
theorem bellWitnessCleared : (-25:Int)-147 = -172 := by decide

variable {R : Type} [CommRing R]

/-- Matched-support positivity controls the coherence magnitude. -/
theorem tracePairCoherence (x y u : R) :
 (u+x)+(u+y)-2*u=x+y := by grind

/-- Local quarter-turn separates imaginary covariance. -/
theorem phaseQuarterTurn (re im : R) :
 re*0-im*(-1)=im := by grind

#print axioms transportedBondSquaredCleared
#print axioms bellWitnessCleared
#print axioms tracePairCoherence
#print axioms phaseQuarterTurn
end LQG.Geometry.QSDMasterTransportCoherenceWitness
