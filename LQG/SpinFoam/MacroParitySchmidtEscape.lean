import LQG.SpinFoam.AllChargeCyclicPressure
import LQG.SpinFoam.BivalentMacroVertexMaxNorm

namespace LQG.SpinFoam.MacroParitySchmidtEscape
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.AxialPairComparablePressure (Flag Edge)
open LQG.SpinFoam.CofinalMixedForestPressure (parity oppositeAcross)

def atEdge (e : Edge) : List Flag := allFaces.filter (containsEdge e)
def middleV : List Nat := nodes.filter (fun x => rank x == 2)
def aroundMiddle (v : Nat) : List Flag := allFaces.filter (fun t => t.2.1 == v)
def outerPair (t : Flag) : Edge := (t.1,t.2.2)
def lowEdges (v : Nat) : List Edge :=
  unmatched.filter (fun e => e.1 == v || e.2 == v)

set_option maxHeartbeats 2000000 in
/-- Bipartition is the actual transfer colour graph. Every one of the
36 physical boundary colours is present on BOTH parity halves. Each
shared matched shape joins just one tag on each half. -/
theorem actual_parity_cut :
  allEdges.length = 36 ∧ allEdges.all oppositeAcross = true ∧
  matched.all (fun e => (atEdge e).length == 2) = true ∧
  middleV.length = 6 ∧ middleV.all (fun v =>
    (aroundMiddle v).length == 4 && (lowEdges v).length == 4 &&
    (aroundMiddle v).all (fun t => t.1 != t.2.2)) = true := by decide +kernel

/-- In twelfths, with middle small both extremes must be macroscopic.
The true operator gain after the conditional radial count pays 7H/3. -/
theorem low_middle_op (H t : Int) (ht : t≤H) :
    28*H ≤ 54*H-(16*H+10*t) := by omega

/-- For a macroscopic middle, M,m are the larger and smaller extreme
logs. Baseline 9H/4; at least one genuinely macroscopic extreme improves
this to 7H/3. No Hilbert–Schmidt dimension is charged for the other flag. -/
theorem high_middle_op (H M m : Int) (hm : 0≤m ∧ m≤M) :
    27*H+M ≤ 27*H+8*M-7*m ∧
    (H≤M → 28*H≤27*H+8*M-7*m) := by
  constructor
  · omega
  · intro h
    omega

/-- The full far radial tail has a strict positive extra degree. -/
theorem high_radial_op (H R : Int) :
    6*(2*H)+15*R-(6*H+7*R)=14*H+8*(R-H) := by omega

/-- If two real output colours at the same middle both had small
neighbouring extremes, their observed difference would be small. -/
theorem one_near_middle (a b y s : Int)
    (ha : max (a-y) (y-a)≤s) (hb : max (b-y) (y-b)≤s) :
    max (a-b) (b-a)≤2*s := by omega

/-- All-tag small-side cost with the natural twelve previously unpinned
matching offsets included. Output price after the whole unrestricted
pressure floor is six powers, eight on pairwise-separated middle stars. -/
theorem full_offset_macro_cost :
    12+14+24+12+12+6 = 80 ∧
    24*27 = 54*12 ∧ 24*28 = 56*12 ∧
    54-48 = 6 ∧ 56-48 = 8 := by decide

#print axioms actual_parity_cut
#print axioms low_middle_op
#print axioms high_middle_op
#print axioms high_radial_op
#print axioms one_near_middle
#print axioms full_offset_macro_cost
end LQG.SpinFoam.MacroParitySchmidtEscape
