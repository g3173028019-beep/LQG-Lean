import Init
namespace LQG.Continuum.EPRLReggeGlobalMiddleRigidity
def cross (a b c d : Int) := a*d-b*c
theorem actualDirections : cross 1 3 (-1) 4=7 ∧ cross 1 3 1 0 = -3 ∧
    cross (-1) 4 1 0 = -4 := by decide
theorem coplanarSoft : (4: Int)*1-3*(-1)=7 ∧ (4:Int)*3-3*4=0 := by decide
theorem pauliObstruction : (4:Int)*3*cross 1 3 (-1) 4=84 := by decide
theorem quarterExponent : 84^2/2=3528 := by decide
end LQG.Continuum.EPRLReggeGlobalMiddleRigidity
