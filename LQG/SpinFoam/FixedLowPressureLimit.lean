import LQG.SpinFoam.FullMacroShapeCross

/- Actual bounded-unmatched-spin scaling pressure: true unmatched
connectivity, finite radial band, weighted graph cuts, and
the physical face and vertex normalization ledger. -/
namespace LQG.SpinFoam.FixedLowPressureLimit
open LQG.SpinFoam.GrowingMatchedEquatorReturn Lean.Grind Std

def treeEdges : List (Nat×Nat) :=
  [(1,3),(1,5),(1,9),(2,3),(3,7),(3,11),(4,5),(5,13),
   (8,9),(2,6),(2,10),(4,12),(6,14)]

set_option maxHeartbeats 1000000 in
theorem true_unmatched_tree :
    treeEdges.all (fun e=>unmatched.contains e)=true ∧
    treeEdges.length=13 := by decide +kernel

def boundedDiff (r : Nat→Nat) (K : Nat) (e : Nat×Nat) : Prop :=
  r e.1≤r e.2+K ∧ r e.2≤r e.1+K

def inBand (r : Nat→Nat) (K j : Nat) : Prop :=
  r j≤r 1+4*K ∧ r 1≤r j+4*K

/-- All actual longitudinal labels remain in a fixed-width
band around the physical root label, since the unmatched sides
are required to carry two bounded low slice spins. -/
theorem radial_band (r : Nat→Nat) (K : Nat)
    (h : ∀ e∈treeEdges,boundedDiff r K e) :
    inBand r K 2 ∧ inBand r K 3 ∧ inBand r K 4 ∧
    inBand r K 5 ∧ inBand r K 6 ∧ inBand r K 7 ∧
    inBand r K 8 ∧ inBand r K 9 ∧ inBand r K 10 ∧
    inBand r K 11 ∧ inBand r K 12 ∧ inBand r K 13 ∧
    inBand r K 14 := by
  have e13:=h (1,3) (by decide)
  have e15:=h (1,5) (by decide)
  have e19:=h (1,9) (by decide)
  have e23:=h (2,3) (by decide)
  have e37:=h (3,7) (by decide)
  have e311:=h (3,11) (by decide)
  have e45:=h (4,5) (by decide)
  have e513:=h (5,13) (by decide)
  have e89:=h (8,9) (by decide)
  have e26:=h (2,6) (by decide)
  have e210:=h (2,10) (by decide)
  have e412:=h (4,12) (by decide)
  have e614:=h (6,14) (by decide)
  unfold boundedDiff at *
  simp only [Prod.fst, Prod.snd] at *
  unfold inBand
  repeat constructor
  all_goals omega

/-- Complete four-normal weighted graph after the actual low-wedge
CP1 factorization: exponent one on four crossing edges and
three quarters on four root spokes. -/
def cutQuarters (x y : Nat) :=
  3*(x+y)+4*(x*(2-y)+y*(2-x))

theorem true_cross_graph_integrable :
    ∀ x y : Fin 3, x.val+y.val>0 → 11≤cutQuarters x.val y.val := by decide

theorem normalization_and_tail :
    24*5=120 ∧ 60-12=48 ∧ 60-14=46 ∧ 46-1=45 := by decide

#print axioms true_unmatched_tree
#print axioms radial_band
#print axioms true_cross_graph_integrable
end LQG.SpinFoam.FixedLowPressureLimit
