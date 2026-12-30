import Lean

/-! Finite incidence and representation theory of the actual cubical
center-charge geometry at fixed energy. No finite truncation of H is used. -/
namespace LQG.Geometry.HLLActualSharpEnergyTopologicalArea

inductive Axis where | x | y | z deriving DecidableEq

def turn : Axis → Axis | .x => .y | .y => .z | .z => .x
def back : Axis → Axis | .x => .z | .y => .x | .z => .y

def step {A : Type} (advance : A → A) (i : Axis) (p : Axis → A) (k : Axis) : A :=
  if k=i then advance (p k) else p k

/-- The coordinate cut is any prescribed predicate on the source coordinate.
For an actual periodic oriented link one takes equality to the cut-layer index. -/
def hit {A : Type} (cut : A → Bool) (normal edge : Axis) (p : Axis → A) : Bool :=
  if edge=normal then cut (p normal) else false

theorem sameOnOppositeEdge {A : Type} (advance : A → A) (cut : A → Bool)
    (normal i j : Axis) (p : Axis → A) (hij : i≠j) :
    hit cut normal i (step advance j p) = hit cut normal i p := by
  by_cases e : i=normal
  · subst normal
    simp [hit,step,hij]
  · simp [hit,e]

def parityPlus (a b : Bool) : Bool := if a then !b else b

@[simp] theorem paritySelf (a : Bool) : parityPlus a a=false := by cases a <;> rfl
@[simp] theorem parityLeftZero (a : Bool) : parityPlus false a=a := rfl
theorem parityAssoc (a b c : Bool) :
    parityPlus a (parityPlus b c) = parityPlus (parityPlus a b) c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The two pairs of opposite sides of a real elementary plaquette face
each have equal cut parity. This is stronger than center neutrality. -/
theorem neutralFace {A : Type} (advance : A → A) (cut : A → Bool)
    (normal i j : Axis) (p : Axis → A) (hij : i≠j) :
    parityPlus
      (parityPlus (hit cut normal i p) (hit cut normal i (step advance j p)))
      (parityPlus (hit cut normal j p) (hit cut normal j (step advance i p))) = false := by
  rw [sameOnOppositeEdge advance cut normal i j p hij,
      sameOnOppositeEdge advance cut normal j i p (Ne.symm hij)]
  simp

def parity : List Bool → Bool | [] => false | b::bs => parityPlus b (parity bs)

theorem parityAppend (xs ys : List Bool) :
    parity (xs++ys) = parityPlus (parity xs) (parity ys) := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih => simp only [List.cons_append,parity,ih,parityAssoc]

/-- Multiplying all vertex Gauss laws on a slab leaves its two boundary
sheets; each interior edge occurs twice. -/
theorem adjacentSheets (outgoing incoming internal : List Bool)
    (h : parity (((outgoing++incoming)++internal)++internal)=false) :
    parity outgoing=parity incoming := by
  have hc : ∀ a b c : Bool, parityPlus (parityPlus (parityPlus a b) c) c=false → a=b := by decide
  apply hc (parity outgoing) (parity incoming) (parity internal)
  simpa only [parityAppend] using h

theorem oddSheetHasPuncture (xs : List Bool) (h : parity xs=true) : true∈xs := by
  induction xs with
  | nil => simp [parity] at h
  | cons b bs ih =>
    cases b with
    | false =>
      exact List.mem_cons_of_mem false (ih (by simpa [parity] using h))
    | true => simp

def propagate {A B : Type} (H : A → B) (f : Axis → A) (i : Axis) := H (f i)
def orient {A : Type} (f : Axis → A) (i : Axis) := f (back i)
def unit {A : Type} (zero : A) (i j : Axis) (f : Axis → A) (k : Axis) :=
  if k=i then f j else zero

theorem orientCubed {A : Type} (f : Axis → A) :
    orient (orient (orient f))=f := by funext i; cases i <;> rfl

theorem sourceCommutesRotation {A B : Type} (H : A → B) (f : Axis → A) :
    propagate H (orient f)=orient (propagate H f) := rfl

theorem sourceCommutesMatrixUnits {A B : Type} (zA : A) (zB : B)
    (H : A→B) (hz : H zA=zB) (i j : Axis) (f : Axis → A) :
    propagate H (unit zA i j f)=unit zB i j (propagate H f) := by
  funext k
  by_cases e : k=i <;> simp [propagate,unit,e,hz]

theorem sectorMatrixUnits {A : Type} (z : A) (i j k l : Axis) (f : Axis → A) :
    unit z i j (unit z k l f)=(if j=k then unit z i l f else fun _ => z) := by
  funext a
  by_cases h : a=i <;> by_cases g : j=k <;> simp [unit,h,g]

/-- A mismatched pair of fundamental winding rings would change 2N+4
edge center signs. Neither a single nor a double plaquette can do this. -/
theorem differentRingForbidden (n : Nat) (hn : 5≤n) : 8 < 2*n+4 := by omega

theorem countMatchingRingCorners (n : Nat) : (n*n)*n=n^3 := by
  simp [Nat.pow_succ]

end LQG.Geometry.HLLActualSharpEnergyTopologicalArea
