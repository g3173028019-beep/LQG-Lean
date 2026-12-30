import Lean

/- Support for the three-rank cap defect census and the rest-frame folding
   algebra. No real semiclassical integral is formalised by this leaf. -/
namespace LQG.SpinFoam.FoldedCapCollapse
open Lean.Grind

/-- Vertex-local time parity is an involution on wedge transports.
    Folding both wedges of a composable pair in the SAME cell preserves
    its equal-path law. We do not claim the folds on different cells cancel. -/
theorem twoWedgeFold {G : Type} (op : G → G → G) (e : G)
    (assoc : ∀ x y z, op (op x y) z=op x (op y z))
    (one : ∀ x, op e x=x)
    (sA sB sC X Y : G) (sq : op sB sB=e) :
    op (op sC (op Y sB)) (op sB (op X sA)) =
    op sC (op (op Y X) sA) := by
  calc
    _ = op sC (op Y (op sB (op sB (op X sA)))) := by simp only [assoc]
    _ = op sC (op Y (op X sA)) := by rw [← assoc sB sB _, sq, one]
    _ = _ := by rw [assoc Y X sA]

variable {K : Type} [CommRing K]
/-- Infinitesimal sign reflection flips a pure 1+1 wedge boost and leaves
    its same-triangle axes alone. This is independent of wedge magnitudes. -/
theorem reversedBoostLaw (c₁ s₁ c₂ s₂ : K) :
   c₁*c₂ + (-s₁)*(-s₂)=c₁*c₂+s₁*s₂ ∧
   (-s₁)*c₂+c₁*(-s₂)=-(s₁*c₂+c₁*s₂) := by
  constructor <;> grind only

/-- Euclidean common spacelike tetra: the two correlation coefficients of its
    PM direction cannot both approach opposite unit values for nonparallel rays. -/
theorem tripleGramSchur (c x y : K) :
    1-c^2-x^2-y^2+2*c*x*y=(1-c^2)*(1-x^2)-(y-c*x)^2 := by grind only

def singles : List Nat := [1,2,4,8]
def pairs : List Nat := [3,5,6,9,10,12]
def triples : List Nat := [7,11,13,14]
def inc (x y : Nat) := (x &&& y) == x
def edge (x y : Nat) := x != y && (inc x y || inc y x)
def flag (a b c : Nat) := singles.contains a && pairs.contains b && triples.contains c &&
  inc a b && inc b c
def flags : List (Nat × Nat × Nat) := singles.flatMap fun a =>
  pairs.flatMap fun b => (triples.filter (flag a b)).map fun c => (a,b,c)
def inFlag (x : Nat) (t : Nat × Nat × Nat) := x==t.1 || x==t.2.1 || x==t.2.2

/-- Every triple of ranks 1,2,3 contains a comparable pair. Thus three
    failed flags, missing at least one vertex on *each* rank, cannot contain
    all large radial vertices if the low ones are an antichain. -/
theorem threeRanksNotAntichain :
    singles.length=4 ∧ pairs.length=6 ∧ triples.length=4 ∧ flags.length=24 ∧
    singles.all (fun a => pairs.all (fun b => triples.all (fun c =>
      edge a b || edge a c || edge b c))) = true := by decide

def chosen : List (Nat × Nat × Nat) := [(1,3,7),(2,10,11),(4,5,13),(8,12,14)]
def omitted := ((List.range 14).map (·+1)).filter fun x => !(chosen.any (inFlag x))
theorem sharpCountInCombinatoricsOnly :
    chosen.length=4 ∧ chosen.all (fun f => flag f.1 f.2.1 f.2.2) = true ∧
    omitted=[6,9] ∧ edge 6 9=false := by decide

/-- Exact flat-boundary comparison certificates used with strict continuity. -/
theorem capAngleAndLengthGuards :
    3*334>975 ∧ 400*3025 < 361*3376 ∧ 24*20=480 := by decide

#print axioms twoWedgeFold
#print axioms threeRanksNotAntichain
end LQG.SpinFoam.FoldedCapCollapse
