import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The original regular negative-constraint-energy Gowdy square-root
clock. Exact band Jacobian and transformed genuine L² spectral density
bound, using Mathlib's Lebesgue change of variables. This is the physical
clock smoothness transfer in §5 of the complete-scattering note. No
unrestricted invariance principle is substituted. -/
namespace LQG.Phenomenology.GowdyPhysicalClockJacobianRepair
open Set MeasureTheory
open scoped Topology

noncomputable def clock (γ lam : ℝ) : ℝ := Real.sqrt (-2*γ^2*lam)
noncomputable def inverseClock (γ h : ℝ) : ℝ := -h^2/(2*γ^2)
noncomputable def clockDerivative (γ lam : ℝ) : ℝ := -γ^2/clock γ lam

lemma clock_pos (γ lam : ℝ) (hγ : 0 < γ) (hlam : lam < 0) : 0 < clock γ lam := by
  unfold clock
  exact Real.sqrt_pos.2 (mul_pos_of_neg_of_neg (by nlinarith [sq_pos_of_pos hγ] : -2*γ^2 < 0) hlam)

theorem actual_clock_inverse (γ lam : ℝ) (hγ : 0 < γ) (hlam : lam < 0) :
    inverseClock γ (clock γ lam) = lam := by
  unfold inverseClock clock
  have hp : 0 < -2*γ^2*lam := mul_pos_of_neg_of_neg (by nlinarith [sq_pos_of_pos hγ] : -2*γ^2<0) hlam
  rw [Real.sq_sqrt hp.le]
  field_simp [hγ.ne']
  <;> ring

theorem actual_clock_derivative (γ lam : ℝ) (hγ : 0 < γ) (hlam : lam < 0) :
    HasDerivAt (clock γ) (clockDerivative γ lam) lam := by
  have hlin : HasDerivAt (fun x : ℝ => (-2*γ^2)*x) (-2*γ^2) lam :=
    hasDerivAt_const_mul _
  have hp : 0 < (-2*γ^2)*lam := mul_pos_of_neg_of_neg (by nlinarith [sq_pos_of_pos hγ] : -2*γ^2<0) hlam
  have hsq := hlin.sqrt hp.ne'
  change HasDerivAt (fun x : ℝ => Real.sqrt ((-2*γ^2)*x)) (-γ^2/Real.sqrt (-2*γ^2*lam)) lam
  convert hsq using 1
  field_simp [(Real.sqrt_pos.2 hp).ne']
  <;> ring

theorem actual_clock_inj_on (γ : ℝ) (hγ : 0 < γ) :
    InjOn (clock γ) (Iio (0:ℝ)) := by
  intro lam hlam μ hμ h
  have hm := congrArg (inverseClock γ) h
  rw [actual_clock_inverse γ lam hγ hlam,actual_clock_inverse γ μ hγ hμ] at hm
  exact hm

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The actual inverse clock density includes precisely the inverse
absolute Jacobian h/γ², not the square-root frequency or its reciprocal
without the physical gamma factor. -/
noncomputable def pushedDensity (γ : ℝ) (f : ℝ → H) (h : ℝ) : H :=
  (h/γ^2) • f (inverseClock γ h)

theorem actual_clock_density_identity (γ lam : ℝ) (f : ℝ → H)
    (hγ : 0 < γ) (hlam : lam<0) :
    |clockDerivative γ lam| * ‖pushedDensity γ f (clock γ lam)‖^2 =
      (clock γ lam/γ^2)*‖f lam‖^2 := by
  have hp := clock_pos γ lam hγ hlam
  unfold pushedDensity clockDerivative
  rw [actual_clock_inverse γ lam hγ hlam, norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ clock γ lam/γ^2), mul_pow,
    abs_div, abs_neg, abs_of_nonneg (sq_nonneg γ), abs_of_pos hp]
  field_simp [hγ.ne',hp.ne']
  <;> ring

/-- True Lebesgue norm identity on the compact regular band. The output
frequency set is the actual image of the negative energy band by the
physical clock. -/
theorem actual_clock_density_norm (γ a b : ℝ) (f : ℝ → H)
    (hγ : 0 < γ) (hb : b < 0) :
    (∫ h in clock γ '' Icc a b, ‖pushedDensity γ f h‖^2) =
      ∫ lam in Icc a b, (clock γ lam/γ^2)*‖f lam‖^2 := by
  have hj : ∀ lam ∈ Icc a b, HasDerivWithinAt (clock γ) (clockDerivative γ lam) (Icc a b) lam :=
    fun lam hlam => (actual_clock_derivative γ lam hγ (hlam.2.trans_lt hb)).hasDerivWithinAt
  have hi : InjOn (clock γ) (Icc a b) :=
    (actual_clock_inj_on γ hγ).mono (fun lam hlam => hlam.2.trans_lt hb)
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hj hi]
  apply setIntegral_congr_fun measurableSet_Icc
  intro lam hlam
  exact actual_clock_density_identity γ lam f hγ (hlam.2.trans_lt hb)

/-- Actual uniform multiplier bound on the regular spectral band. -/
theorem actual_clock_jacobian_bound (γ a b : ℝ) (hγ : 0 < γ) (hb : b<0)
    (hab : a≤b) :
    ∀ lam ∈ Icc a b, 0 ≤ clock γ lam/γ^2 ∧
      clock γ lam/γ^2 ≤ clock γ a/γ^2 := by
  intro lam hlam
  have hlam0 := hlam.2.trans_lt hb
  refine ⟨div_nonneg (clock_pos γ lam hγ hlam0).le (sq_nonneg _), ?_⟩
  apply div_le_div_of_nonneg_right _ (sq_nonneg γ)
  unfold clock
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hlam.1 (sq_nonneg γ)]

/-- The unitary spectral-frequency pushforward really retains square
integrability and its norm is bounded by the original L² norm, times the
finite maximum inverse absolute derivative. It is the exact physical
clock used in the analytic local scattering, not an arbitrary time
reparameterization. -/
theorem actual_clock_density_L2 (γ a b : ℝ) (f : ℝ → H)
    (hγ : 0 < γ) (hab : a≤b) (hb : b<0)
    (hf : IntegrableOn (fun lam => ‖f lam‖^2) (Icc a b)) :
    IntegrableOn (fun h => ‖pushedDensity γ f h‖^2) (clock γ '' Icc a b) ∧
    (∫ h in clock γ '' Icc a b, ‖pushedDensity γ f h‖^2) ≤
      (clock γ a/γ^2)*(∫ lam in Icc a b, ‖f lam‖^2) := by
  let C := clock γ a/γ^2
  have hC : 0 ≤ C := div_nonneg (clock_pos γ a hγ (hab.trans_lt hb)).le (sq_nonneg _)
  have hdom : IntegrableOn (fun lam => C*‖f lam‖^2) (Icc a b) := hf.const_mul _
  have hpoint : ∀ lam ∈ Icc a b, (clock γ lam/γ^2)*‖f lam‖^2 ≤ C*‖f lam‖^2 :=
    fun lam hlam => mul_le_mul_of_nonneg_right (actual_clock_jacobian_bound γ a b hγ hb hab lam hlam).2 (sq_nonneg _)
  have hm : AEStronglyMeasurable (fun lam : ℝ => clock γ lam/γ^2)
      (volume.restrict (Icc a b)) := (show Continuous (fun lam : ℝ => clock γ lam/γ^2) by
      unfold clock; fun_prop).aestronglyMeasurable
  have hprod : IntegrableOn (fun lam => (clock γ lam/γ^2)*‖f lam‖^2) (Icc a b) := by
    apply hdom.mono' (hm.mul hf.1)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with lam hlam
    change ‖(clock γ lam/γ^2)*‖f lam‖^2‖ ≤ C*‖f lam‖^2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (actual_clock_jacobian_bound γ a b hγ hb hab lam hlam).1 (sq_nonneg _))]
    exact hpoint lam hlam
  have hj : ∀ lam ∈ Icc a b, HasDerivWithinAt (clock γ) (clockDerivative γ lam) (Icc a b) lam :=
    fun lam hlam => (actual_clock_derivative γ lam hγ (hlam.2.trans_lt hb)).hasDerivWithinAt
  have hi : InjOn (clock γ) (Icc a b) :=
    (actual_clock_inj_on γ hγ).mono (fun lam hlam => hlam.2.trans_lt hb)
  refine ⟨?_, ?_⟩
  · apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hj hi _).mpr
    have he : EqOn (fun lam => |clockDerivative γ lam| • ‖pushedDensity γ f (clock γ lam)‖^2)
        (fun lam => (clock γ lam/γ^2)*‖f lam‖^2) (Icc a b) :=
      fun lam hlam => actual_clock_density_identity γ lam f hγ (hlam.2.trans_lt hb)
    exact (integrableOn_congr_fun he measurableSet_Icc).mpr hprod
  · rw [actual_clock_density_norm γ a b f hγ hb]
    calc
      (∫ lam in Icc a b, (clock γ lam/γ^2)*‖f lam‖^2) ≤ ∫ lam in Icc a b, C*‖f lam‖^2 :=
        integral_mono_ae hprod hdom (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with lam hlam
          exact hpoint lam hlam)
      _ = C*(∫ lam in Icc a b, ‖f lam‖^2) := integral_const_mul _ _

#print axioms actual_clock_derivative
#print axioms actual_clock_density_norm
#print axioms actual_clock_density_L2
end LQG.Phenomenology.GowdyPhysicalClockJacobianRepair
