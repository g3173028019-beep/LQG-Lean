import Std
/-!
Finite neutral-outcome selection for the sharp radical-three spherical
area subspace. The physical reduction from the area spectrum to these
colours, asymptotic observer laws and renewal analysis are in the note.
-/
namespace LQG.Phenomenology.HorizonSharpSectorNeutrality

/-- Powers of the elementary positive area-unit pair (2,1). -/
def radial : Nat → Nat × Nat
  | 0 => (1,0)
  | n+1 => let p := radial n; (2*p.1+3*p.2, p.1+2*p.2)

def colour (n : Nat) : Nat := (radial n).1 - 1
def units (n : Nat) : Nat := (radial n).2

theorem radial_pos (n : Nat) : 0 < (radial n).1 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [radial]; omega

theorem radial_opposite (n : Nat) : ((radial n).1 + (radial n).2) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [radial]; omega

theorem measured_charge_parity (n : Nat) : colour n % 2 = units n % 2 := by
  have hp := radial_pos n
  have h := radial_opposite n
  unfold colour units
  omega

def cost : List Nat → Nat
  | [] => 0
  | n :: ns => units n + cost ns

/-- A fusion history; triangle constraints and the physical level wall
can only discard histories, not change their parity. -/
inductive Path : Nat → List Nat → Nat → Prop
  | nil (h : Nat) : Path h [] h
  | cons {h a h' out : Nat} {rest : List Nat} :
      h' ≤ h + colour a → h ≤ colour a + h' → colour a ≤ h + h' →
      h' % 2 = (h + colour a) % 2 → Path h' rest out →
      Path h (a :: rest) out

theorem transported_parity {h out : Nat} {word : List Nat}
    (p : Path h word out) : out % 2 = (h + cost word) % 2 := by
  induction p with
  | nil h => simp [cost]
  | @cons h a h' out rest _ _ _ par _ ih =>
    have ha := measured_charge_parity a
    simp only [cost]
    omega

theorem odd_sector_has_no_spherical_singlet (word : List Nat)
    (hm : cost word % 2 = 1) : ¬ Path 0 word 0 := by
  intro p
  have hp := transported_parity p
  simp at hp
  omega

/-- Finite enumeration from the physical fusion step. If the remaining
area is <= 8 sqrt(3), precisely units (1,1) and (6,4) can contribute. -/
def endings (h j : Nat) : List Nat :=
  (List.range (h+j+1)).filter fun r =>
    decide (h ≤ j+r ∧ j ≤ h+r ∧ r%2 = (h+j)%2)
def countSmall : Nat → Nat → Nat → Nat
  | 0, m, h => if m=0 ∧ h=0 then 1 else 0
  | fuel+1, m, h =>
    if m=0 then (if h=0 then 1 else 0) else
      let next := fun j y => if y ≤ m then
        ((endings h j).map fun r => countSmall fuel (m-y) r).sum else 0
      next 1 1 + next 6 4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem eight_units_have_fifteen_states : countSmall 8 8 0 = 15 := by decide

end LQG.Phenomenology.HorizonSharpSectorNeutrality
