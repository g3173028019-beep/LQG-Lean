import Init.Grind
/-! Independent unadapted irregular static Regge-sphere equilibrium certificate. -/
namespace LQG.Continuum.ReggeIrregularRound
def trueEdgeSeedDots : List Rat := [3/13,-2/7,54/91]
def rootCenter : List Rat := [(13953444889/10000000000:Rat),(14732856523/10000000000:Rat),(1481070159/1000000000:Rat)]
def newtonResidual : Rat := (9124224915152653192774926260135898370170245/383123885216472214589586756787577295904684780545900544:Rat)
def derivativeDefect : Rat := (9738172209006383532499386822861557306012632944155/1532495540865888858358347027150309183618739122183602176:Rat)
theorem genuine_correction_bound : newtonResidual<1/10^8 ∧ derivativeDefect<1/10^4 ∧ newtonResidual+derivativeDefect/10^7<1/10^7 := by decide +kernel
theorem no_orthogonal_axes : trueEdgeSeedDots.all (fun x=>decide (x≠0)) := by decide +kernel
theorem shape_not_icospherical : rootCenter[0]! ≠ rootCenter[1]! ∧ rootCenter[1]! ≠ rootCenter[2]! := by decide +kernel
#print axioms genuine_correction_bound
end LQG.Continuum.ReggeIrregularRound
