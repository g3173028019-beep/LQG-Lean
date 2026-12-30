import Std.Tactic

/-! Universal entrywise frequency filtering on any finite recoupling block:
all other matrix elements can be killed by a polynomial in the *double
commutator* with the unsquared transverse area. This is a Lie-algebra
filter, not postulating spectral-projector pulses or powers of area. -/
namespace LQG.Kinematics.KS.RawAreaControl
open Lean.Grind
variable {R I : Type} [CommRing R]

abbrev MatrixWord (I R : Type) := I → I → R

def diagAd (d : I → R) (X : MatrixWord I R) (i j : I) :=
  d i * X i j - X i j * d j

def cut (d : I → R) (w : R) (X : MatrixWord I R) (i j : I) :=
  diagAd d (diagAd d X) i j - w * X i j

theorem cut_entry (d : I → R) (w : R) (X : MatrixWord I R) (i j : I) :
    cut d w X i j=((d i-d j)^2-w)*X i j := by
  unfold cut diagAd
  grind only

def filterRows (d : I → R) (X : MatrixWord I R) : List R → MatrixWord I R
  | [] => X
  | w::ws => cut d w (filterRows d X ws)

def response (x : R) : List R → R
  | [] => 1
  | w::ws => (x-w)*response x ws

theorem filtered_entry (d : I → R) (X : MatrixWord I R) (ws : List R) (i j : I) :
    filterRows d X ws i j=response ((d i-d j)^2) ws * X i j := by
  induction ws with
  | nil => change X i j=1*X i j; grind only
  | cons w ws ih => rw [filterRows,cut_entry,ih,response]; grind only

theorem vanishing_frequency (x : R) (ws : List R) (inList : x ∈ ws) :
    response x ws=0 := by
  induction ws with
  | nil => simp at inList
  | cons w ws ih =>
    rcases List.mem_cons.mp inList with h | h
    · rw [response,h]; grind only
    · rw [response,ih h]; grind only

theorem remove_transition (d : I → R) (X : MatrixWord I R) (ws : List R)
    (i j : I) (excluded : (d i-d j)^2 ∈ ws) : filterRows d X ws i j=0 := by
  rw [filtered_entry,vanishing_frequency _ _ excluded]; grind only

/-- This difference of derivatives is the strict concavity numerator of
sqrt(J(J+1)), responsible for isolating individual nearest transitions. -/
theorem area_gap_curvature (J : R) : (2*J+1)^2-4*J*(J+1)=1 := by grind only

/-- First repeated elementary area frequency on the positive integer
spin ladder. It produces an exact inter-sector determinant constraint. -/
theorem repeated_charge : 8*(8+1:Nat)=6^2*(1*(1+1)) := by decide

end LQG.Kinematics.KS.RawAreaControl
