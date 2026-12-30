import LQG.Continuum.EPRLTreeDiskAbsolute

/-! Genuine closed rim: the base spins and ABV_r all become inner
summation variables, and AB itself is a free internal metric edge. -/
namespace LQG.Continuum.EPRLCyclicMetricBell
open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.EPRLTreeDiskAbsolute (nativeDisk)

def base : List Cell := [[0,1,2],[0,1,3]]
def rim : List Cell := [[4,5],[5,6],[6,7],[7,8],[8,9],[4,9]]
def cells := nativeDisk base rim
def spins := base ++ (List.range 6).map fun i => [0,1,4+i]
theorem nativeCyclicFreeEdge :
    cells.length=12 ∧ innerSub cells 2 = [[0,1]] ∧
    (innerSub cells 3).length=8 ∧ spins.all (innerSub cells 3).contains=true ∧
    (innerT cells).length=18 := by decide +kernel

/-- Both even cut tetrahedra are bivalent, forcing equality of the
independently summed base spins, without prescribing their common value. -/
theorem commonBase (p q h : Nat)
    (a : p ≤ h+0+0) (b : h ≤ p+0+0) (c : q ≤ h+0+0) (d : h ≤ q+0+0) :
    p=q ∧ h=p := by omega

def couple (a b : Nat) := (List.range (a+b+1)).filter fun k =>
  a≤b+k && b≤a+k && (a+b+k)%2 == 0
def oddCut (u : Nat) := (couple 1 1).flatMap fun k => couple u k
theorem firstThreeUnmeasuredBaseSectors :
    oddCut 0 = [0,2] ∧ oddCut 1 = [1,1,3] ∧ oddCut 2 = [2,0,2,4] := by
  decide +kernel

/-- The two base faces contribute independently even though native
invariance ties their labels. Each of N even faces adds a separate d_u. -/
theorem trueDimensionCount (d w : Nat) (N : Nat) :
    d^2*(d*w)^N = d^2*(d^N*w^N) := by
  rw [Nat.mul_pow]

end LQG.Continuum.EPRLCyclicMetricBell
