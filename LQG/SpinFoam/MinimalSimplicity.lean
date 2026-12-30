import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-spin weak versus strong simplicity on the bottom SU(2) K-type of
a unitary principal series irrep. All operator entries below are the canonical
basis formulas of Ding–Rovelli arXiv:1006.1294v3, Eqs. (20)–(21); their
identification with the generators of the unitary representation is literature
input. We prove their finite-spin consequences, *not* a strong constraint. -/
namespace LQG.SpinFoam.Simplicity
open Complex
noncomputable section

/-- C=K+γL in the conventions of Ding–Rovelli. In H(k,p), k=j here. -/
def beta (j p : ℝ) := j*p/(j*(j+1))
def compressedC3 (γ j p m : ℝ) := (γ-beta j p)*m

theorem shifted_weak (γ j m : ℝ) (hj : 0 < j) :
    compressedC3 γ j (γ*(j+1)) m = 0 := by
  unfold compressedC3 beta
  field_simp
  ring

theorem unshifted_residual (γ j m : ℝ) (hj : 0 < j) :
    compressedC3 γ j (γ*j) m = γ*m/(j+1) := by
  unfold compressedC3 beta
  field_simp
  ring

/-- The magnitude squared of the upward coefficient α_(j+1);
separate the magnetic ladder factor, and keep both spin and boost labels. -/
def alphaUpSq (j p : ℝ) :=
  (((j+1)^2-j^2)*((j+1)^2+p^2)) / ((j+1)^2*(4*(j+1)^2-1))

theorem shifted_alpha (γ j : ℝ) (hj : 0 ≤ j) :
    alphaUpSq j (γ*(j+1)) = (1+γ^2)/(2*j+3) := by
  have h : 0 < 4*(j+1)^2-1 := by nlinarith [sq_nonneg j]
  unfold alphaUpSq
  apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero _ (by linarith)) h.ne') (by positivity)).mpr
  ring

/-- Three j+1 matrix elements (in the 3,+,- basis). Signs on K± matter for
matrix elements but disappear from squared leakage. -/
def upperC3 (j p m : ℝ) : ℂ := I * (Real.sqrt (alphaUpSq j p) : ℝ) *
    (Real.sqrt ((j+1)^2 - m^2) : ℝ)
def upperCplus (j p m : ℝ) : ℂ := -(I * (Real.sqrt (alphaUpSq j p) : ℝ)) *
    (Real.sqrt ((j+m+1)*(j+m+2)) : ℝ)
def upperCminus (j p m : ℝ) : ℂ := I * (Real.sqrt (alphaUpSq j p) : ℝ) *
    (Real.sqrt ((j-m+1)*(j-m+2)) : ℝ)

private theorem sqrtNorm (t : ℝ) (ht : 0 ≤ t) :
    normSq ((Real.sqrt t : ℝ):ℂ) = t := by rw [normSq_ofReal,Real.mul_self_sqrt ht]

private theorem mag_pos {j m : ℝ} (hj : 0 ≤ j) (hm : |m| ≤ j) : 0 < (j+1)^2-m^2 := by
  have hh := (sq_le_sq₀ (abs_nonneg m) hj).mpr hm
  rw [sq_abs] at hh
  nlinarith

theorem shifted_nonzero_leakage (γ j m : ℝ) (hj : 0 ≤ j) (hm : |m| ≤ j) :
    upperC3 j (γ*(j+1)) m ≠ 0 := by
  have hα : 0 < alphaUpSq j (γ*(j+1)) := by rw [shifted_alpha γ j hj]; positivity
  unfold upperC3
  exact mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'))
    (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mag_pos hj hm)).ne')

/-- For a bottom-spin magnetic ket, the shifted prescription has zero
within-spin simplicity matrix elements; the total upward leakage summed over
Cartesian 1,2,3 equals (1+γ²)(j+1), independent of m. -/
theorem total_shifted_leakage (γ j m : ℝ) (hj : 0 ≤ j) (hm : |m| ≤ j) :
    normSq (upperC3 j (γ*(j+1)) m) +
      (normSq (upperCplus j (γ*(j+1)) m) + normSq (upperCminus j (γ*(j+1)) m))/2 =
      (1 + γ^2)*(j+1) := by
  have hα : 0 < alphaUpSq j (γ*(j+1)) := by rw [shifted_alpha γ j hj]; positivity
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
  have hPlus : 0 ≤ (j+m+1)*(j+m+2) := mul_nonneg (by linarith) (by linarith)
  have hMinus : 0 ≤ (j-m+1)*(j-m+2) := mul_nonneg (by linarith) (by linarith)
  simp only [upperC3,upperCplus,upperCminus,normSq_mul,normSq_neg,normSq_I,one_mul,
    sqrtNorm _ hα.le,sqrtNorm _ (mag_pos hj hm).le,sqrtNorm _ hPlus,sqrtNorm _ hMinus]
  rw [shifted_alpha γ j hj]
  field_simp
  ring

/-- Relative rms defect squared in units of the SU(2) Casimir j(j+1). -/
theorem relative_shifted_leakage (γ j m : ℝ) (hj : 0 < j) (hm : |m| ≤ j) :
    (normSq (upperC3 j (γ*(j+1)) m) +
      (normSq (upperCplus j (γ*(j+1)) m) + normSq (upperCminus j (γ*(j+1)) m))/2) /
        (j*(j+1)) = (1 + γ^2)/j := by
  rw [total_shifted_leakage γ j m hj.le hm]
  field_simp

#print axioms shifted_weak
#print axioms unshifted_residual
#print axioms shifted_nonzero_leakage
#print axioms relative_shifted_leakage
end
end LQG.SpinFoam.Simplicity
