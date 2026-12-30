import LQG.Continuum.Weyl
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Explicit SU(2) angular gluing. x=cos(a), y=cos(b) for class angles.
The relative axes have uniform inner product u on [-1,1].
No four-dimensional EPRL gluing or irrelevance of spacetime lattice deformations
is inferred from this one-group-variable calculation. -/
noncomputable section
open Real Polynomial MeasureTheory intervalIntegral
open scoped Interval BigOperators
namespace LQG.Continuum.Weyl

def axisMean (k : ℕ) (a b : ℝ) : ℝ :=
  (∫ u in (-1:ℝ)..1, (Chebyshev.U ℝ k).eval
    (Real.cos a * Real.cos b + (Real.sin a * Real.sin b)*u))/2

private theorem primitive (k : ℕ) (c d : ℝ) :
    (((k:ℝ)+1)*d) * (∫ u in (-1:ℝ)..1, (Chebyshev.U ℝ k).eval (c+d*u)) =
    (Chebyshev.T ℝ ((k:ℤ)+1)).eval (c+d) - (Chebyshev.T ℝ ((k:ℤ)+1)).eval (c-d) := by
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => c+d*u) d s := by
    simpa using (((hasDerivAt_id' s).const_mul d).const_add c)
  have hD (s : ℝ) : ((Chebyshev.T ℝ ((k:ℤ)+1)).derivative).eval (c+d*s) =
    ((k:ℝ)+1) * (Chebyshev.U ℝ k).eval (c+d*s) := by
    simp [Chebyshev.T_derivative_eq_U]
  have hp (s : ℝ) : HasDerivAt (fun u => (Chebyshev.T ℝ ((k:ℤ)+1)).eval (c+d*u))
        ((((k:ℝ)+1)*d)*(Chebyshev.U ℝ k).eval (c+d*s)) s := by
    have hh := HasDerivAt.comp_of_eq s ((Chebyshev.T ℝ ((k:ℤ)+1)).hasDerivAt (c+d*s)) (hd s) rfl
    rw [hD] at hh
    simpa only [Function.comp_def, mul_right_comm ((k:ℝ)+1) d] using hh
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1:ℝ)) (b := 1)
    (fun x _ => hp x) (Continuous.intervalIntegrable
      (continuous_const.mul ((Chebyshev.U ℝ k).continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))) _ _)
  rw [intervalIntegral.integral_const_mul] at hi
  simpa only [mul_one, mul_neg_one, sub_eq_add_neg] using hi

private theorem axis_swap (k : ℕ) (a b : ℝ) : axisMean k a b = axisMean k b a := by
  unfold axisMean
  rw [mul_comm (Real.cos a) _, mul_comm (Real.sin a) _]

private theorem axis_central (k : ℕ) (a b : ℝ) (ha : Real.sin a=0) :
    ((k:ℝ)+1)*axisMean k a b = char k a * char k b := by
  have h := Real.sin_sq_add_cos_sq a
  rw [ha] at h
  have hcos : Real.cos a = 1 ∨ Real.cos a = -1 := by
    have hz : (Real.cos a-1)*(Real.cos a+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with hplus | hminus
    · exact Or.inl (sub_eq_zero.mp hplus)
    · exact Or.inr (by linarith)
  rcases hcos with hcos | hcos
  · simp [axisMean, char, ha, hcos]; exact Or.inl (by ring)
  · simp [axisMean, char, ha, hcos, Chebyshev.U_eval_neg_one, Chebyshev.U_eval_neg]
    ring

/-- Exact SU(2) product-character formula, including both central and generic holonomy. -/
theorem axis_character (k : ℕ) (a b : ℝ) :
    ((k:ℝ)+1) * axisMean k a b = char k a * char k b := by
  by_cases ha : Real.sin a=0
  · exact axis_central k a b ha
  by_cases hb : Real.sin b=0
  · rw [axis_swap, mul_comm (char k a) _]; exact axis_central k b a hb
  have h := primitive k (Real.cos a * Real.cos b) (Real.sin a * Real.sin b)
  rw [← Real.cos_sub, ← Real.cos_add, Chebyshev.T_real_cos, Chebyshev.T_real_cos] at h
  push_cast at h
  have hh := Real.two_mul_sin_mul_sin (((k:ℝ)+1)*a) (((k:ℝ)+1)*b)
  rw [← mul_sub, ← mul_add] at hh
  rw [← hh] at h
  have sc (v : ℝ) : char k v * Real.sin v = Real.sin (((k:ℝ)+1)*v) := by simp [char]
  rw [← sc a, ← sc b] at h
  apply mul_left_cancel₀ (mul_ne_zero ha hb)
  unfold axisMean
  linarith only [show (Real.sin a * Real.sin b) *
      (((k:ℝ)+1) * ((∫ u in (-1:ℝ)..1, (Chebyshev.U ℝ k).eval
      (Real.cos a * Real.cos b + Real.sin a*Real.sin b*u))/2)) -
      (Real.sin a * Real.sin b)*(char k a*char k b) = 0 by linear_combination h/2]

/-- Central-sector Haar gluing of TWO genuine class characters, through its
radial and relative-axis integrals, not a postulated diagonal operator. -/
theorem glue_characters (m n : ℕ) (a : ℝ) :
    (2/Real.pi) * (∫ b in 0..Real.pi, char m b * axisMean n a b * (Real.sin b)^2) =
      if m=n then char n a/((n:ℝ)+1) else 0 := by
  have hd : (n:ℝ)+1 ≠ 0 := by positivity
  have hs (b : ℝ) : char m b * axisMean n a b * (Real.sin b)^2 =
      (char n a/((n:ℝ)+1))*(char m b * char n b * (Real.sin b)^2) := by
    field_simp [hd]
    linear_combination (char m b * (Real.sin b)^2) * axis_character n a b
  rw [intervalIntegral.integral_congr (fun b _ => hs b), intervalIntegral.integral_const_mul]
  have ho := char_orthogonal m n
  unfold pair at ho
  by_cases he : m=n
  · rw [ite_eq_left he] at ho ⊢
    linear_combination (char n a/((n:ℝ)+1)) * ho
  · rw [ite_eq_right he] at ho ⊢
    linear_combination (char n a/((n:ℝ)+1)) * ho

#print axioms axis_character
#print axioms glue_characters
end LQG.Continuum.Weyl
