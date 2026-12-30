import LQG.Phenomenology.GowdyScatteringAnalyticRepair
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Actual local weak Duhamel derivative pairing bound converted to the
uniform vector L² tail estimate, with the complete Hilbert duality test
(not a finite Fock-channel test). -/
namespace LQG.Phenomenology.GowdyWeakDuhamelRepair
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Quantitative local smoothness of the first graph factor and square
integrability of the second give exactly the norm-squared Duhamel tail.
The weak identity is tested with the actual full difference vector. -/
theorem weak_duhamel_norm_tail (u : ℝ → H) (g : H → ℝ → ℝ) (f : ℝ → ℝ)
    (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hg_nonneg : ∀ x r, 0 ≤ g x r) (hf_nonneg : ∀ r, 0 ≤ f r)
    (hg : ∀ x, MemLp (g x) 2 volume) (hf : MemLp f 2 volume)
    (hsmooth : ∀ x, (∫ r, (g x r) ^ 2) ≤ C ^ 2 * ‖x‖ ^ 2)
    (hweak : ∀ t s, t ≤ s → ∀ x,
      |⟪x, u t-u s⟫_ℝ| ≤ M * ∫ r in Ioc t s, g x r * f r) :
    ∀ t s, t ≤ s → dist (u t) (u s) ^ 2 ≤ (M*C) ^ 2 * ∫ r in Ioi t, ‖f r‖ ^ 2 := by
  intro t s hts
  let d := u t-u s
  let B := ∫ r in Ioi t, (f r)^2
  have hB : 0 ≤ B := integral_nonneg (fun r => sq_nonneg (f r))
  have hg2 : Integrable (fun r => (g d r)^2) := (hg d).integrable_sq
  have hi : Integrable (fun r => g d r * f r) := (hg d).integrable_mul hf
  have hmono : (∫ r in Ioc t s, g d r * f r) ≤ ∫ r in Ioi t, g d r * f r :=
    integral_mono_measure (Measure.restrict_mono_set _ (fun r hr => hr.1))
      (ae_of_all _ (fun r => mul_nonneg (hg_nonneg d r) (hf_nonneg r))) hi.restrict
  have hA : (∫ r in Ioi t, (g d r)^2) ≤ C^2 * ‖d‖^2 :=
    (integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun r => sq_nonneg (g d r))) hg2).trans
      (hsmooth d)
  have hAsqrt : Real.sqrt (∫ r in Ioi t, (g d r)^2) ≤ C*‖d‖ := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨mul_nonneg hC (norm_nonneg _), by rw [mul_pow]; exact hA⟩
  have hgp : MemLp (g d) (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Ioi t)) := by
    simpa using (hg d).restrict (Ioi t)
  have hfp : MemLp f (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Ioi t)) := by
    simpa using hf.restrict (Ioi t)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := volume.restrict (Ioi t)) Real.HolderConjugate.two_two
    (ae_of_all _ (hg_nonneg d)) (ae_of_all _ hf_nonneg) hgp hfp
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hholder
  have hw := hweak t s hts d
  change |⟪d,d⟫_ℝ| ≤ _ at hw
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hw
  have hnorm : ‖d‖ ≤ M*C*Real.sqrt B := by
    by_cases hzero : ‖d‖ = 0
    · rw [hzero]
      positivity
    have hpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    apply le_of_mul_le_mul_right _ hpos
    calc
      ‖d‖ * ‖d‖ = ‖d‖^2 := by ring
      _ ≤ M*(∫ r in Ioc t s, g d r*f r) := hw
      _ ≤ M*(∫ r in Ioi t, g d r*f r) := mul_le_mul_of_nonneg_left hmono hM
      _ ≤ M*(Real.sqrt (∫ r in Ioi t, (g d r)^2) * Real.sqrt B) :=
        mul_le_mul_of_nonneg_left hholder hM
      _ ≤ M*((C*‖d‖)*Real.sqrt B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAsqrt (Real.sqrt_nonneg _)) hM
      _ = (M*C*Real.sqrt B)*‖d‖ := by ring
  have hp := pow_le_pow_left₀ (norm_nonneg d) hnorm 2
  calc
    dist (u t) (u s)^2 = ‖d‖^2 := by rw [dist_eq_norm]
    _ ≤ (M*C*Real.sqrt B)^2 := hp
    _ = (M*C)^2 * ∫ r in Ioi t, ‖f r‖^2 := by
      rw [mul_pow, Real.sq_sqrt hB]
      congr 1
      simp only [B, Real.norm_eq_abs, sq_abs]

/-- Complete-space limit of the actual weak Duhamel comparison follows from
the displayed integrated dual test (both smooth weights use all modes).
This is the analytic implication used for lapse and finite-band clock
scattering. -/
theorem weak_duhamel_smooth_limit (u : ℝ → H) (g : H → ℝ → ℝ) (f : ℝ → ℝ)
    (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hg_nonneg : ∀ x r, 0 ≤ g x r) (hf_nonneg : ∀ r, 0 ≤ f r)
    (hg : ∀ x, MemLp (g x) 2 volume) (hf : MemLp f 2 volume)
    (hsmooth : ∀ x, (∫ r, (g x r)^2) ≤ C^2*‖x‖^2)
    (hweak : ∀ t s, t ≤ s → ∀ x,
      |⟪x,u t-u s⟫_ℝ| ≤ M*∫ r in Ioc t s, g x r*f r) :
    ∃ w : H, Tendsto u atTop (𝓝 w) := by
  apply GowdyScatteringAnalyticRepair.duhamel_tail_limit u f (M*C)
  · simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_sq
  · exact weak_duhamel_norm_tail u g f C M hC hM hg_nonneg hf_nonneg hg hf hsmooth hweak

#print axioms weak_duhamel_norm_tail
#print axioms weak_duhamel_smooth_limit
end LQG.Phenomenology.GowdyWeakDuhamelRepair
