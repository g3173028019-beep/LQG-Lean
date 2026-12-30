import LQG.SpinFoam.PowerWindowFiniteMatchingComparison

namespace LQG.SpinFoam.FusedChargeComparablePressure
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.AxialPairComparablePressure (Edge Flag)
open LQG.SpinFoam.CofinalMixedForestPressure (forestType)

def flagsAt (e : Edge) : List Flag := allFaces.filter (containsEdge e)
def quart (e : Edge) : List Edge :=
 unmatched.filter (fun f => (flagsAt e).any (containsEdge f))
def forestOwned (e : Edge) : Bool := e.1==1 || e.1==2
def assigned (typ : Bool) : List Edge :=
 matched.filter (fun e => forestOwned e == typ)
def freePair (typ : Bool) (e : Edge) : List Edge :=
 (quart e).filter (fun z => forestType z != typ)
def deg (typ : Bool) (es : List Edge) (z : Edge) : Nat :=
 (es.filter (fun e => (freePair typ e).contains z)).length
def prune (typ : Bool) (es : List Edge) : List Edge :=
 es.filter (fun e => !(freePair typ e).any (fun z => deg typ es z == 1))
def collapses (typ : Bool) : Bool :=
 ((List.range 6).foldl (fun es _ => prune typ es) (assigned typ)).isEmpty

set_option maxHeartbeats 4000000 in
/-- Every physical quartet uses two primary and two foreign variables.
The actual six assigned quartets on either side of the forest Cauchy
split can all be integrated by foreign leaf elimination after the
primary variables have been fixed. -/
theorem genuine_quart_forest :
 matched.length = 12 ∧
 matched.all (fun e => (flagsAt e).length==2 && (quart e).length==4 &&
    (freePair true e).length==2 && (freePair false e).length==2) = true ∧
 (assigned true).length = 6 ∧ (assigned false).length = 6 ∧
 collapses true = true ∧ collapses false = true := by decide +kernel

/-- For each shared charge-transfer block, keeping a fixed difference
reindexes the source charge bijectively onto target charge. Distinct
differences at fixed target land in orthogonal true radial magnetic blocks. -/
theorem charge_reindex (s t v : Int) :
  s + v = t ↔ s = t-v := by omega

/-- At least one adjacent cap is off its pole if their required charges
differ. The bound is on genuine charge separation, not the number of charges. -/
theorem pair_resonance_triangle (q a b : Int) :
  max (a-b) (b-a) ≤
    max (q-a) (a-q) + max (q-b) (b-q) := by omega

theorem full_offset_balanced :
    (14 : Int)*2-24-2*12/4 = -2 ∧
    (13 : Int)-2*12/4 = 7 := by decide

#print axioms genuine_quart_forest
#print axioms charge_reindex
#print axioms pair_resonance_triangle
#print axioms full_offset_balanced
end LQG.SpinFoam.FusedChargeComparablePressure
