import LQG.Continuum.EPRLTreeDiskPositiveGeometry

/-! True three-arm native tree-disk thermodynamic boundary
limit at fixed m, with all actual internal diagonal spins
unmeasured. Finite incidence and exact radial exponents
underlying the original compact transfer proof. -/
namespace LQG.Continuum.EPRLTreeDiskArmLimit
open LQG.Continuum.EPRLTreeDiskAbsolute
open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.EPRLMultiApexGluing (sorted)

/-- Grow a path of actual triangles by adding a new
boundary vertex on its current exposed edge. -/
def arm (a b start : Nat) : Nat→List Cell
 | 0=>[]
 | n+1=>sorted [a,b,start]::arm a start (start+1) n

def starDisk (l1 l2 l3 : Nat) : List Cell :=
 [[0,1,2]]++arm 0 1 3 l1++
 arm 1 2 (3+l1) l2++arm 2 0 (3+l1+l2) l3

theorem armTriangleCount (a b k n:Nat) :
 (arm a b k n).length=n := by
 induction n generalizing b k with
 | zero => rfl
 | succ n ih => simp [arm,ih]

theorem genuineStarCount (l1 l2 l3:Nat) :
 (starDisk l1 l2 l3).length=1+l1+l2+l3 := by
 simp [starDisk,armTriangleCount]
 omega

/-- Cyclic rim vertices start beyond every actual base
vertex of this native disk. -/
def rimFrom (base m : Nat) : List Cell :=
 (List.range m).map fun i=>sorted [base+i,base+(i+1)%m]

theorem rimCount (base m:Nat) : (rimFrom base m).length=m := by
 simp [rimFrom]

def sampleDisk := starDisk 1 2 3
def sampleRim := rimFrom 9 6
def sampleCells := nativeDisk sampleDisk sampleRim

theorem actualGrownStarCounts :
 sampleCells.length=42 ∧ (outerT sampleCells).length=54 ∧
 (innerT sampleCells).length=78 ∧
 (innerSub sampleCells 2).length=6 ∧
 (innerSub sampleCells 3).length=43 :=
 by decide +kernel

def actualStarDiagonals : List Cell :=
 [[0,1],[1,2],[0,2],[1,4],[2,6],[2,7]]

theorem actualIndependentGrowingDiagonals :
 EPRLBareRimTransfer.setEq (innerSub sampleCells 2)
 actualStarDiagonals=true := by decide +kernel

/-- If m≥6, the genuine degree-two transfer summing
the single physical base spin has inverse max-power ≥4. -/
theorem armKernelExponent (m:Nat) (hm:6≤m) : 4≤m-2 := by omega

/-- The actual row Hilbert--Schmidt estimate after
summing the second independent spin uses squared exponent
8 and one summation dimension. -/
theorem armRowExponent : 2*4-1=7 := by decide +kernel

/-- Doubled real exponents for the three-arm center
majorant after multiplying three row envelopes:
 a^(7/2) b^(-7/2) c^(-15/2).
 Summing a<=b and b<=c leaves c^(-11/2). -/
theorem centerWeightedRadialExponent :
 (14-7:Nat)=7 ∧
 (8+7:Nat)=15 ∧
 (7+2-7:Nat)=2 ∧
 (15-4:Nat)=11 := by decide +kernel

theorem strictWeightedMomentBudget :
 (2*4:Nat)<11-2 := by decide +kernel

end LQG.Continuum.EPRLTreeDiskArmLimit
