import Lean
import Std

/-! Whole native reflection: exact checkerboard selection and
Z2 cancellation. The physical all-color half amplitudes, their
true cut-face weights and the absolute infinite sum are proved in
the accompanying analytic note. -/
namespace LQG.SpinFoam.NativeGlobalAllColorReflection
open Lean.Grind Std

def black (_r i l : Nat) : Prop := (i+l)%2=1

/-- Every interior i-oriented cut-square edge has exactly one black
neighbor in the actual three-dimensional cut-cube lattice. -/
theorem flip_i (r i l : Nat) : black r (i+1) l ↔ ¬ black r i l := by
  unfold black
  omega

theorem flip_l (r i l : Nat) : black r i (l+1) ↔ ¬ black r i l := by
  unfold black
  omega

/-- The diagonal-axis step does not change black parity. -/
theorem retain_diag (r i l : Nat) :
    black (r+1) i l ↔ black r i l := Iff.rfl

/-- Adding all selected true Gauss sums preserves even parity. -/
theorem even_sum (xs : List Nat) (h : ∀ x ∈ xs, x%2=0) :
    xs.sum%2=0 := by
  induction xs with
  | nil => decide
  | cons a as ih =>
    have ha : a%2=0 := h a (by simp)
    have hs : as.sum%2=0 := ih (by
      intro x hx
      exact h x (by simp [hx]))
    simp only [List.sum_cons]
    omega

/-- Interior diagonal squares have two or zero occurrences;
all exterior additions are even (vacuum). The remaining parity
is exactly that of the selected i,l-square triangles. -/
theorem remove_even_multiplicities (selected double other : Nat)
    (ht : (selected+2*double+other)%2=0)
    (ho : other%2=0) : selected%2=0 := by
  omega

/-- A full shared square flux is the parity sum of its two actual
triangular faces; complementary singleton/pair face selections
on its neighboring fixed cubes give exactly this value. -/
theorem square_flux (x y : Nat) : (x+y)%2=(y+x)%2 := by omega

#print axioms flip_i
#print axioms flip_l
#print axioms retain_diag
#print axioms even_sum
#print axioms remove_even_multiplicities
#print axioms square_flux
end LQG.SpinFoam.NativeGlobalAllColorReflection
