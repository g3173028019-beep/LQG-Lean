import Std
/-! Arbitrary finite chronological two-channel Maxwell interaction
transfer. These are the exact algebraic polarization classes of the
continuous interaction equations discretized on any finite grid. No
finite Euler grid is asserted to be the exact continuous propagator. -/
namespace LQG.Phenomenology.MaxwellDualityTransfer
open Std Lean.Grind

structure Mat (R : Type) where
  a : R
  b : R
  c : R
  d : R

variable {R : Type} [Field R]

def plus (X Y : Mat R) : Mat R :=
  ⟨X.a+Y.a, X.b+Y.b, X.c+Y.c, X.d+Y.d⟩

def scale (s:R) (X:Mat R) : Mat R :=
  ⟨s*X.a,s*X.b,s*X.c,s*X.d⟩

def times (X Y : Mat R) : Mat R :=
  ⟨X.a*Y.a+X.b*Y.c, X.a*Y.b+X.b*Y.d,
    X.c*Y.a+X.d*Y.c, X.c*Y.b+X.d*Y.d⟩

def id : Mat R := ⟨1,0,0,1⟩
def zero : Mat R := ⟨0,0,0,0⟩

/-- Commutes with the oriented quarter turn J. -/
def even (X:Mat R) : Prop := X.a=X.d ∧ X.b= -X.c
/-- Anticommutes with J, equivalently symmetric tracefree. -/
def odd (X:Mat R) : Prop := X.a= -X.d ∧ X.b=X.c

theorem even_plus (X Y:Mat R) (hx:even X) (hy:even Y) :
    even (plus X Y) := by
  unfold even at *
  change X.a+Y.a=X.d+Y.d ∧ X.b+Y.b= -(X.c+Y.c)
  grind

theorem odd_plus (X Y:Mat R) (hx:odd X) (hy:odd Y) :
    odd (plus X Y) := by
  unfold odd at *
  change X.a+Y.a= -(X.d+Y.d) ∧ X.b+Y.b=X.c+Y.c
  grind

theorem even_scale (s:R) (X:Mat R) (hx:even X) :
    even (scale s X) := by
  unfold even at *
  change s*X.a=s*X.d ∧ s*X.b= -(s*X.c)
  grind

theorem odd_scale (s:R) (X:Mat R) (hx:odd X) :
    odd (scale s X) := by
  unfold odd at *
  change s*X.a= -(s*X.d) ∧ s*X.b=s*X.c
  grind

theorem odd_odd_even (X Y:Mat R) (hx:odd X) (hy:odd Y) :
    even (times X Y) := by
  unfold odd at hx hy
  unfold even times
  dsimp
  grind

theorem odd_even_odd (X Y:Mat R) (hx:odd X) (hy:even Y) :
    odd (times X Y) := by
  unfold odd at hx
  unfold even at hy
  unfold odd times
  dsimp
  grind

/-- A chronological interaction: phase scalars may themselves be complex
when instantiated in a complex-field model. -/
structure Step (R : Type) where
  z : Mat R
  phaseA : R
  phaseB : R

def advance (s:Step R) (A B:Mat R) : Mat R × Mat R :=
  (plus A (scale s.phaseA (times s.z B)),
   plus B (scale s.phaseB (times s.z A)))

theorem step_preserves (s:Step R) (A B:Mat R)
    (hz:odd s.z) (ha:even A) (hb:odd B) :
    even (advance s A B).1 ∧ odd (advance s A B).2 := by
  exact ⟨even_plus _ _ ha (even_scale _ _ (odd_odd_even _ _ hz hb)),
    odd_plus _ _ hb (odd_scale _ _ (odd_even_odd _ _ hz ha))⟩

def transfer : List (Step R) → Mat R → Mat R → Mat R × Mat R
  | [], A, B => (A,B)
  | s::ss, A, B =>
    let p := advance s A B
    transfer ss p.1 p.2

theorem full_transfer_preserves (steps:List (Step R)) (A B:Mat R)
    (hs:∀ s∈steps, odd s.z)
    (ha:even A) (hb:odd B) :
    even (transfer steps A B).1 ∧ odd (transfer steps A B).2 := by
  induction steps generalizing A B with
  | nil => exact ⟨ha,hb⟩
  | cons s ss ih =>
    have hz:=hs s List.mem_cons_self
    have htail : ∀ t∈ss, odd t.z := by
      intro t ht
      exact hs t (List.mem_cons_of_mem _ ht)
    obtain ⟨hA,hB⟩:=step_preserves s A B hz ha hb
    exact ih (advance s A B).1 (advance s A B).2 htail hA hB

theorem physical_initial_transfer (steps:List (Step R))
    (hs:∀ s∈steps, odd s.z) :
    even (transfer steps id zero).1 ∧ odd (transfer steps id zero).2 := by
  have ha:even (id:Mat R) := by unfold even id; grind
  have hb:odd (zero:Mat R) := by unfold odd zero; grind
  exact full_transfer_preserves steps id zero hs ha hb

end LQG.Phenomenology.MaxwellDualityTransfer
#print axioms LQG.Phenomenology.MaxwellDualityTransfer.physical_initial_transfer
