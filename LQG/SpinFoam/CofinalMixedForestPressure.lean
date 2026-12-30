import LQG.SpinFoam.AllTagRadialExteriorTail
import LQG.SpinFoam.CofinalPhysicalColumns

/- Arithmetic and finite graph certificates for the full physical cofinal
mixed-scale pressure estimate. The noncompact boost analysis appears in
AxialPairComparablePressure and the joint operator summation in the note.
No definition identifies the cofinal bound with finite matching-spin pressure. -/
namespace LQG.SpinFoam.CofinalMixedForestPressure
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.InteriorLowAllTagPressure
open LQG.SpinFoam.AxialPairComparablePressure
open LQG.SpinFoam.AllTagRadialExteriorTail (reach)

def parity (t : Flag) : Bool :=
 let (a,b,c,d) := order t
 ([decide (a>b),decide (a>c),decide (a>d),decide (b>c),decide (b>d),decide (c>d)].count true)%2 == 0

def oppositeAcross (e : Edge) : Bool :=
 match allFaces.filter (containsEdge e) with
 | [t,u] => parity t != parity u
 | _ => false

set_option maxHeartbeats 1000000 in
/-- The true graph admits a two-layer tag routing: all incident side slots
leave an even flag and enter an odd flag. Thus a shared unmatched side meets
both complementary pairs of radial/exterior recouplings. -/
theorem parity_routing : allEdges.all oppositeAcross = true ∧
 (allFaces.filter parity).length = 12 ∧
 (allFaces.filter (fun t => !(parity t))).length = 12 := by decide +kernel

def lower (e : Edge) : Bool := rank e.2 == 2
def chosen (m : Nat) : Bool := [3,6,12].contains m
def forestType (e : Edge) : Bool :=
 if lower e then chosen (middle e) else !(chosen (middle e))
def primary (typ : Bool) : List Edge :=
 unmatched.filter (fun e => forestType e == typ)
def component (E : List Edge) (v : Nat) : List Nat :=
 (List.range 14).foldl (fun vs _ => reach E vs) [v]

def baseGood (typ : Bool) : Bool :=
 let E := primary typ
 let lowerComp := component E 1
 let upperComp := component E 7
 E.length == 12 && lowerComp.length == 7 && upperComp.length == 7 &&
 lowerComp.all (fun v => !(upperComp.contains v)) &&
 nodes.all (fun v => lowerComp.contains v || upperComp.contains v)

set_option maxHeartbeats 1800000 in
/-- Both partition classes have 14 vertices, two connected components
and 12 actual distinct physical edges, hence are forests. -/
theorem actual_base_forests : baseGood true = true ∧ baseGood false = true ∧
 unmatched.eraseDups.length = 24 := by decide +kernel

def squareArcs (c : Nat) : List (Edge × Edge) :=
 let edges := sqEdges c
 match edges.filter lower, edges.filter (fun e => !(lower e)) with
 | [l0,l1],[h0,h1] => [(l0,h0),(h0,l1),(l1,h1),(h1,l0)]
 | _,_ => []
def arcs : List (Edge × Edge) := middleSets.flatMap squareArcs

def isFlagArc (t : Flag) (a : Edge × Edge) : Bool :=
 containsEdge a.1 t && containsEdge a.2 t
def trueArc (a : Edge × Edge) : Bool :=
 forestType a.1 != forestType a.2 &&
 (allFaces.filter (fun t => isFlagArc t a)).length == 1

set_option maxHeartbeats 2000000 in
/-- Each genuine flag contributes one assigned angular edge. In the forest of
its tail, the head is foreign and has just this one incident angular edge;
the other angular edge at that head belongs to the other forest. The leaf rule
works before and after replacing a radial subdivision by its Gauss-band edge. -/
theorem actual_angular_forest_wiring :
 arcs.length = 24 ∧ arcs.all trueArc = true ∧
 allFaces.all (fun t => (arcs.filter (isFlagArc t)).length == 1) = true ∧
 unmatched.all (fun e =>
   (arcs.filter (fun a => a.1 == e)).length == 1 &&
   (arcs.filter (fun a => a.2 == e)).length == 1) = true := by
 decide +kernel

def bit (p : Bool) : Nat := if p then 1 else 0

/-- Cleared fourth powers per edge at one logarithmic threshold: i active
radials and k active external colours. Incidence gains, allocated angular
gains, and the physical Gauss-band shortcut when only radials are active. -/
def score4 (i k : Nat) : Nat :=
 i*(2-k) + 2*k + k + (if 0<i && k==0 then 2 else 0)

/-- Once an admissible box has at least two active labels (or none), each
incident high extreme radial vertex can be charged 20/28 and each high
middle vertex 15/28 to this one physical edge. -/
theorem layer_edge_credit (ext mid src tgt : Bool)
    (h : bit ext + bit mid + bit src + bit tgt ≠ 1) :
    20*bit ext + 15*bit mid ≤ 7*score4 (bit ext+bit mid) (bit src+bit tgt) := by
  cases ext <;> cases mid <;> cases src <;> cases tgt <;>
    simp_all [score4,bit]

/-- When no radial is high, a pair of highs on a pure exterior side still
gets an absolute negative shell margin, not just the radial lower bound. -/
theorem pure_exterior_signal : 7*score4 0 2 = 42 := by decide

/-- The generous constant allowed for the finitely many exceptional
thresholds comes from the true four-valent cut: maximum dimension scale
cannot exceed six times the second one if the side is not identically zero. -/
theorem dyadic_side_second (m a b c s : Nat) (h : m ≤ a+b+c)
    (ha : a < 2*s) (hb : b < 2*s) (hc : c < 2*s) :
    m < 6*s := by omega

/-- Actual extreme vertices have degree 3, middle vertices degree 4.
The assigned credit is 60/28 at either high radial vertex, versus the
radial weight and cardinality cost 56/28, leaving exactly 1/7. -/
theorem strict_layer_margin (E M : Nat) :
  3*20*E + 4*15*M = 56*(E+M) + 4*(E+M) := by omega

#print axioms parity_routing
#print axioms actual_base_forests
#print axioms actual_angular_forest_wiring
#print axioms layer_edge_credit
#print axioms dyadic_side_second
#print axioms strict_layer_margin
end LQG.SpinFoam.CofinalMixedForestPressure
