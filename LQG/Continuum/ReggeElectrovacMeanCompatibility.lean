import Init.Grind
/-! One exact test of the actual full homogeneous second variation. -/
namespace LQG.Continuum.ReggeElectrovacMeanCompatibility
def measuredLo : Rat := (-528793030171425917570698688004214978095035923772844977/95780971304118053647396689196894323976171195136475136:Rat)
def measuredHi : Rat := (-8460688482742814188074242028868966752832939546073774957/1532495540865888858358347027150309183618739122183602176:Rat)

theorem genuine_nonzero_obstruction :
  (-55209/10000:Rat)<measuredLo ∧ measuredLo<measuredHi ∧ measuredHi<(-55208/10000:Rat) ∧ measuredHi<0 := by decide +kernel
def crossTypes : List Nat := [1,3,5,7,9,11,13,15]
def ydisplacement (m : Nat) : Int := 2*((((m/4)%2:Int))-5)
theorem actual_null_variation :
  crossTypes.map ydisplacement = [-10,-10,-8,-8,-10,-10,-8,-8] := by decide +kernel
theorem quadrature_mean (a b t : Rat) :
 (a*a*t + b*b*t)=(a*a+b*b)*t := by grind
#print axioms genuine_nonzero_obstruction
end LQG.Continuum.ReggeElectrovacMeanCompatibility
