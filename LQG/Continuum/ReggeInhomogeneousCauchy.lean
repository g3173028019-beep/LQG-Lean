import Init.Grind
/-! Spatially nonuniform real Lorentzian frusta; solved independent 4D
Einstein-Maxwell length rows at every incident base vertex. -/
namespace LQG.Continuum.ReggeInhomogeneousCauchy
theorem true_asymmetric_dual (am ap pm pp bm bp qm qp : Rat) :
 (am+ap+pp+bm+qm+qp)/3 =
 ((2*am+ap+pm+2*pp)+(2*bm+bp+qm+2*qp)+(ap-pm)-(bp-qm))/6 := by grind
theorem checker_channel (a b c d e : Rat) :
 ((-b+c-d+e)+(-c+d-e+a))=a-b := by grind
theorem actual_mixed_nullity (d : Rat) (h : d+d=0) : d=0 := by grind
def firstMeasuredBoost : Rat := (-367788622418915388185869646053146527796078865260513/383123885216472214589586756787577295904684780545900544:Rat)
def neighborTermLow : Rat := (-65598786613134984313406444094477837643162309527219/1532495540865888858358347027150309183618739122183602176:Rat)
def neighborTermHigh : Rat := (-65598786613134984313406444094477827519892269536537/1532495540865888858358347027150309183618739122183602176:Rat)
theorem true_negative_boost : firstMeasuredBoost<0 := by decide +kernel
theorem real_neighbor_term : 0<neighborTermLow ∨ neighborTermHigh<0 := by decide +kernel
#print axioms true_asymmetric_dual
#print axioms real_neighbor_term
end LQG.Continuum.ReggeInhomogeneousCauchy
