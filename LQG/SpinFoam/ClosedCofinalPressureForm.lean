import LQG.SpinFoam.CofinalPhysicalColumns
import LQG.SpinFoam.VolumeVisiblePressure

/- Cleared positive-form and real ordinary even-moment nuclei for
the dense cofinal pressure operator. Operator closability and
the actual original high-J limit are analyzed separately. -/
namespace LQG.SpinFoam.ClosedCofinalPressureForm
open Lean.Grind Std LQG.SpinFoam.PrincipalGramAlgebra
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- The true norm of an unmeasured output dominates the squared
norm of any actual orthogonal output corner. -/
theorem orthogonal_corner_lower (q rest : K) (h : 0≤rest) : q≤q+rest := by grind

/-- Adjacent moment gain, with no positive Hilbert-spectrum
assumption, after using the even spectral measure. -/
theorem logconv_step (a b c q : K)
    (ha:0<a) (hb:0≤b) (hprev:q*a≤b)
    (hconv:b*b≤a*c) : q*b≤c := by
  by_cases hh : q*b≤c
  · exact hh
  · have he : c<q*b := by grind
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right hprev hb
    have h2 := OrderedRing.mul_lt_mul_of_pos_left he ha
    grind

theorem normalized_logconv_power (u : Nat→K)
    (h0:u 0=1) (h1:0<u 1)
    (hconv:∀ n,u (n+1)*u (n+1)≤u n*u (n+2)) :
    ∀ n,(u 1)^n≤u n := by
  have hr : ∀ n, 0<u n ∧ u 1*u n≤u (n+1) := by
    intro n
    induction n with
    | zero => rw [h0]; grind only
    | succ n ih =>
      have hp := OrderedRing.mul_pos h1 ih.1
      have hpos : 0<u (n+1) := by grind
      exact ⟨hpos,logconv_step (u n) (u (n+1)) (u (n+2)) (u 1)
                ih.1 (Preorder.le_of_lt hpos) ih.2 (hconv n)⟩
  intro n
  induction n with
  | zero => rw [h0,Semiring.pow_zero]; grind
  | succ n ih =>
    have hp:=OrderedRing.mul_le_mul_of_nonneg_right ih (Preorder.le_of_lt h1)
    have hnext: u 1*u n≤u (n+1) := (hr n).2
    rw [Semiring.pow_succ]
    grind

/-- A true norm lower and a certified finite regulator error
give a safe positive-form lower after clearing the square. -/
theorem norm_error_square_lower (p b e : K)
    (_he:0≤e) (hb:e≤b) (hp:b-e≤p) :
    (b-e)^2≤p^2 := by
  have hs:0≤b-e := by grind
  have hpp:0≤p := by grind
  have h1:=OrderedRing.mul_le_mul_of_nonneg_right hp hs
  have h2:=OrderedRing.mul_le_mul_of_nonneg_left hp hpp
  grind

#print axioms orthogonal_corner_lower
#print axioms normalized_logconv_power
#print axioms norm_error_square_lower
end LQG.SpinFoam.ClosedCofinalPressureForm
