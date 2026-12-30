import LQG.Phenomenology.ThiemannIsotropic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exact constants in the December 2026 shear-fraction result
Gan et al., arXiv:2604.08912v2 (9 December), (33),(44)–(49), (103)–(109).
We give an independent global sinc estimate with no numerical extremum
search, re-evaluate the rational Fourier constants, and verify exactly how a
uniform Hessian bound yields a one-sided drift/barrier. The global
basin/trapping theorem and the numerical ensemble are not inputs or outputs
of this algebraic certificate.
-/
namespace LQG.Phenomenology.December2026

open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann
noncomputable section

private theorem sinc_lower_pos {x : ℝ} (hx : 0 < x) : -(2/9 : ℝ) ≤ Real.sinc x := by
  rw [Real.sinc_of_ne_zero hx.ne',le_div_iff₀ hx]
  by_cases hp : x ≤ Real.pi
  · have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hx.le hp
    linarith
  · by_cases hf : (9/2 : ℝ) ≤ x
    · linarith [Real.neg_one_le_sin x]
    · let d : ℝ := 3*Real.pi/2-x
      have hd : 0 < d := by dsimp [d]; linarith [Real.pi_gt_three]
      have hle : d ≤ Real.pi/2 := by dsimp [d]; linarith
      have hu : 0 ≤ d/2 := by linarith
      have hu1 : d/2 ≤ 1 := by linarith [Real.pi_lt_four]
      have hp3 : (d/2)^3 ≤ d/2 := by
        nlinarith [mul_nonneg hu (show 0 ≤ 1 - (d/2)^2 by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1)])]
      have hsin : 5/6*(d/2) ≤ Real.sin (d/2) :=
        by linarith [Real.sin_ge_sub_cube hu]
      have hsq : (5/6*(d/2))^2 ≤ (Real.sin (d/2))^2 :=
        pow_le_pow_left₀ (by positivity) hsin _
      have hform : Real.sin x = -(1-2*Real.sin (d/2)^2) := by
        have hl : x = Real.pi + Real.pi/2 - d := by dsimp [d]; ring
        rw [hl,Real.sin_sub,Real.sin_add,Real.cos_add,Real.sin_pi,Real.cos_pi,
          Real.sin_pi_div_two,Real.cos_pi_div_two]
        rw [← show 2*(d/2) = d by ring,Real.cos_two_mul_eq_one_sub]
        simp
      rw [hform]
      have hxd : x=3*Real.pi/2-d := by dsimp [d]; ring
      rw [hxd]
      nlinarith [sq_nonneg (d-8/25),Real.pi_gt_d2]

/-- Uniform -2/9 bound, including zero and both signs. -/
theorem sinc_one_sided (x : ℝ) : -(2/9 : ℝ) ≤ Real.sinc x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [← Real.sinc_neg]; exact sinc_lower_pos (neg_pos.mpr h)
  · norm_num [Real.sinc_zero]
  · exact sinc_lower_pos h

/-- Each positive trace-free cosine mode obeys this radial derivative bound. -/
theorem single_mode_radial (x : ℝ) : -x*Real.sin x ≤ (2/9 : ℝ)*x^2 := by
  by_cases hx : x=0
  · simp [hx]
  · have h := mul_le_mul_of_nonneg_right (sinc_one_sided x) (sq_nonneg x)
    rw [Real.sinc_of_ne_zero hx] at h
    field_simp [hx] at h
    <;> nlinarith

def K (γ : ℝ) := (1+γ^2)^2/3
def C0 (γ : ℝ) := 4*(1+γ^2)*γ^2/3
def Lr (γ : ℝ) := 23*K γ/8 - C0 γ/2
def L0 (γ : ℝ) := 27*K γ/8 - 3*C0 γ/2
def GrUpper (γ : ℝ) := 49/30*(7*K γ/8-C0 γ/2)+297/280*K γ

theorem Lr_simplified (γ : ℝ) : Lr γ = (1+γ^2)*(23+7*γ^2)/24 := by
  unfold Lr K C0; ring

/-- Exact rational gap in the global-adopted-γ certificate; this bound does
not grant validity for arbitrary Immirzi parameter. -/
theorem rational_large_anisotropy_margin :
    Lr (19/80) - (990/1099*GrUpper (19/80) + (2/9)*L0 (19/80)) =
      (606711857:ℝ)/453751603200 := by norm_num [Lr,L0,GrUpper,K,C0]

def classicalShearFraction (γ amp : ℝ) :=
  ((2*(1+γ^2)/3)*amp^2)/(1+(2*(1+γ^2)/3)*amp^2)
def threshold (γ : ℝ) := 32/(55+7*γ^2)

/-- This is the *remote classical* fraction, not a finite-density fraction,
a probability of initial data, or a sharp threshold. -/
theorem fraction_iff_drift (γ amp : ℝ) :
    classicalShearFraction γ amp < threshold γ ↔ Lr γ*amp^2 < 2 := by
  have h : 0 < 1+(2*(1+γ^2)/3)*amp^2 := by positivity
  have h2 : 0 < 55+7*γ^2 := by positivity
  unfold classicalShearFraction threshold
  rw [div_lt_div_iff₀ h h2,Lr_simplified]
  constructor <;> intro he <;> nlinarith

theorem adopted_fraction_interval :
    (57766/100000:ℝ) < threshold (19/80) ∧ threshold (19/80) < 57768/100000 := by
  norm_num [threshold]

/-- Interior drift (47), including the strict sign, conditional on the
radial bound and the normalized constraint χ²=amp²ρᵣ. -/
theorem drift_under_bound {γ amp α χ radial ρr : ℝ} (hα : 0 < α)
    (hρ : 0 < ρr) (ha : classicalShearFraction γ amp < threshold γ)
    (hc : χ^2=amp^2*ρr) (hr : radial ≤ Lr γ*χ^2) :
    -α*(2*ρr-radial) ≤ -α*(2-Lr γ*amp^2)*ρr ∧ -α*(2-Lr γ*amp^2)*ρr < 0 := by
  rw [hc] at hr
  have hd := (fraction_iff_drift γ amp).mp ha
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hr hα.le]
  · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hα) (by linarith)) hρ

/-- At B=−π/2 the integrated radial bound excludes a constraint solution
at nonnegative normalized density. -/
theorem forbidden_left_boundary {γ amp ρr : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρr)
    (ha : classicalShearFraction γ amp < threshold γ) :
    ¬ (ρr ≤ -4*γ^2*(1+γ^2) + (Lr γ/2)*amp^2*ρr) := by
  have hd := (fraction_iff_drift γ amp).mp ha
  have hh : 0 < 4*γ^2*(1+γ^2) := by positivity
  nlinarith [mul_nonneg (show 0 ≤ 2-Lr γ*amp^2 by linarith) hρ]

end
end LQG.Phenomenology.December2026

#print axioms LQG.Phenomenology.December2026.sinc_one_sided
#print axioms LQG.Phenomenology.December2026.drift_under_bound
