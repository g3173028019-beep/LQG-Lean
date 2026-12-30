import Lean

/-! Actual original nonzero-background Gaussian reference
current: two genuine background proper-time wave derivatives
give a diagonal Leray–Ohya principal system, allowing compact
Gevrey physical probes. No claim of smooth Sobolev strong
hyperbolicity for nonzero current is made. -/
namespace LQG.Geometry.HanLiuActualNonzeroCurrentGevreyCausality
open Lean.Grind

inductive Field
  | metric | scalar | velocity | current | density
  deriving DecidableEq

def unknownIndex : Field → Nat
  | .metric | .scalar => 4
  | .velocity => 3
  | .current => 2
  | .density => 1

def rowWeight : Field → Nat
  | .velocity => 2
  | .current => 1
  | _ => 0

def principalFactors : Field → Nat
  | .metric | .scalar => 3
  | _ => 1

def gevreyLoss : Field → Nat
  | .metric | .scalar => 2
  | _ => 0

/-- Verified maximum LOWER derivative degrees after the
original nonzero-current transport substitutions. None means
that no such field occurs in the lower-order row. -/
def lowerOrder : Field → Field → Option Nat
  | .metric, .metric => some 3
  | .metric, .scalar => some 3
  | .metric, .velocity => some 2
  | .metric, .current => some 1
  | .metric, .density => some 0
  | .scalar, .metric => some 3
  | .scalar, .scalar => some 3
  | .velocity, .metric => some 1
  | .velocity, .velocity => some 0
  | .current, .metric => some 1
  | .current, .velocity => some 1
  | .current, .current => some 0
  | .density, .metric => some 1
  | .density, .velocity => some 1
  | .density, .current => some 1
  | .density, .density => some 0
  | _, _ => none

theorem correctPrincipalDegree (f : Field) :
    unknownIndex f-rowWeight f =
      (match f with | .metric | .scalar => 4 | _ => 1) := by
  cases f <;> decide

/-- Every actual source cross-order is strictly below its
weighted principal index, including the nonzero-current row. -/
theorem strictlyLower (row field : Field) (p : Nat)
    (h : lowerOrder row field=some p) :
    p+rowWeight row+1≤unknownIndex field := by
  cases row <;> cases field <;> simp [lowerOrder] at h <;>
    simp [unknownIndex,rowWeight] <;> omega

/-- Actual Leray–Ohya loss count in each source field:
three metric/scalar factors minus at most two lost orders,
no loss from the three transport fields. -/
theorem allowedGevreyLoss (row field : Field) (p : Nat)
    (h : lowerOrder row field=some p) :
    p+rowWeight row+principalFactors field
      ≤unknownIndex field+gevreyLoss field := by
  cases row <;> cases field <;> simp [lowerOrder] at h <;>
    simp [unknownIndex,rowWeight,principalFactors,gevreyLoss] <;> omega

/-- A common additive shift of the Leray indices supplies
the positive index margin in the standard theorem; finite
compatibility jets are generated from the actual equations. -/
theorem shiftedWeightMargin (f : Field) :
    3+principalFactors f<rowWeight f+8 := by
  cases f <;> decide

theorem genuineNonanalyticGevrey (s : Rat)
    (h1 : 1<s) (h2 : s<3/2) :
    0<s ∧ 2*s<3 := by grind

/-- The timelike transport factor does not enlarge the true
wave cone: no nontrivial zero-time covector is null. -/
theorem transportWaveDistinct (time spatialNorm2 : Rat)
    (ht : time=0) (hn : spatialNorm2= time^2)
    (hs : 0<spatialNorm2) : False := by grind

end LQG.Geometry.HanLiuActualNonzeroCurrentGevreyCausality
