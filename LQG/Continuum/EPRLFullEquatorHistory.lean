import Std

/-! True predecessor/successor role arithmetic and local surplus
for the native full macro-equator history obstruction. -/
namespace LQG.Continuum.EPRLFullEquatorHistory

def incomingRole : List Nat := [0,1,2]
def predecessorEquator : List Nat := [1,2,3]
def outgoingRole : List Nat := [2,3,4]
def successorEquator : List Nat := [1,2,3]

theorem exactRoleChange :
    incomingRole.map (·+1)=predecessorEquator ∧
    successorEquator.map (·+1)=outgoingRole := by decide +kernel

theorem forcedRadial (m n r s J : Rat)
    (hm : J≤m) (hn : n≤J/4) (hg : m-n≤r+s) :
    3*J/4≤r+s := by grind

theorem largeRadialEither (r s J : Rat) (h : 3*J/4≤r+s) :
    3*J/8≤r ∨ 3*J/8≤s := by grind

theorem entireFlagPressure :
    (24:Rat)/96=1/4 ∧ 48+24/96=(193:Rat)/4 := by decide +kernel

theorem forcedFlagCountFactor (n : Rat) :
    n^4-2*n^2+1=(n^2-1)^2 := by grind

theorem pressureCountFactor (n : Rat) :
    (24:Rat)*(n^4-2*n^2+1)/96=(n^2-1)^2/4 := by grind

end LQG.Continuum.EPRLFullEquatorHistory
