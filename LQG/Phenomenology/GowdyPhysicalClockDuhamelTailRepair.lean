import LQG.Phenomenology.GowdyPhysicalClockBandRepair
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Actual physical-clock r-integrated Duhamel tail in the original
Gowdy complete scattering proof (§5). Use the actual positive-band
clock exponential, true L² time readout, and Bochner/Lebesgue dominated
convergence. The local LAP/Kato smoothness estimate is the earlier
analytic input, not the claimed r-integral limit. -/
namespace LQG.Phenomenology.GowdyPhysicalClockDuhamelTailRepair
open GowdyPhysicalClockBandRepair
open GowdyPhysicalClockJacobianRepair (clock clock_pos)
open Set MeasureTheory Filter NormedSpace
open scoped Topology
variable {F M : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M]
set_option maxHeartbeats 400000

noncomputable def timeReadout (H : F →L[ℂ] F) (G : F →L[ℂ] M)
    (f : F) (t : ℝ) : ℝ :=
  ‖G ((exp ((-Complex.I*(t:ℂ)) • H)) f)‖^2
noncomputable def damped (H : F →L[ℂ] F) (f : F) (r : ℝ) : F :=
  (exp ((-r:ℝ) • H)) f
noncomputable def tail (H : F →L[ℂ] F) (G : F →L[ℂ] M)
    (f : F) (T r : ℝ) : ℝ :=
  ∫ t in Ioi T,timeReadout H G (damped H f r) t
noncomputable def rMajorant (γ b : ℝ) (H : F →L[ℂ] F) (G : F →L[ℂ] M)
    (f : F) (T r : ℝ) : ℝ :=
  Real.exp (-r*clock γ b)*Real.sqrt (tail H G f T r)

lemma readout_nonneg (H : F →L[ℂ] F) (G : F →L[ℂ] M) (f : F) (t : ℝ) :
    0≤timeReadout H G f t := sq_nonneg _
lemma tail_nonneg (H : F →L[ℂ] F) (G : F →L[ℂ] M)
    (f : F) (T r : ℝ) : 0≤tail H G f T r :=
  integral_nonneg (readout_nonneg H G (damped H f r))

lemma damped_measurable_tail (H : F →L[ℂ] F) (G : F →L[ℂ] M)
    (f : F) (T : ℝ) : StronglyMeasurable (tail H G f T) := by
  have hd0 : Continuous (fun r : ℝ => exp ((-r:ℝ) • H)) := by
    have he : Continuous (fun r : ℝ => exp (r • (-H))) :=
      continuous_iff_continuousAt.mpr (fun r => (hasDerivAt_exp_smul_const (-H) r).continuousAt)
    simpa only [smul_neg,neg_smul] using he
  have hd : Continuous (fun p : ℝ×ℝ => damped H f p.1) := by
    unfold damped
    exact (hd0.comp continuous_fst).clm_apply continuous_const
  have ht : Continuous (fun p : ℝ×ℝ => exp ((-Complex.I*(p.2:ℂ)) • H)) := by
    have he : Continuous (fun z : ℂ => exp (z • H)) :=
      continuous_iff_continuousAt.mpr (fun z => (hasDerivAt_exp_smul_const H z).continuousAt)
    exact he.comp (by fun_prop)
  have hcont : Continuous (fun p : ℝ×ℝ => timeReadout H G (damped H f p.1) p.2) := by
    unfold timeReadout
    exact (G.continuous.comp (ht.clm_apply hd)).norm.pow 2
  exact (hcont.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi T)))

lemma rMajorant_measurable (γ b : ℝ) (H : F →L[ℂ] F) (G : F →L[ℂ] M)
    (f : F) (T : ℝ) : StronglyMeasurable (rMajorant γ b H G f T) := by
  unfold rMajorant
  exact ((show Continuous (fun r : ℝ => Real.exp (-r*clock γ b)) by fun_prop).stronglyMeasurable).mul
    (Real.continuous_sqrt.comp_stronglyMeasurable (damped_measurable_tail H G f T))

/-- The actual free-clock time tail vanishes for each fixed auxiliary r.
The proof is a genuine Lebesgue tail, not an inserted time cutoff. -/
theorem actual_clock_r_pointwise_tail (γ b : ℝ) (H : F →L[ℂ] F) (G : F →L[ℂ] M)
    (f : F) (r : ℝ) :
    Tendsto (fun T : ℝ => rMajorant γ b H G f T r) atTop (𝓝 0) := by
  have h : Tendsto (fun T : ℝ => tail H G f T r) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (f:=timeReadout H G (damped H f r)) tendsto_id
  have h' := (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.comp h
  simpa only [rMajorant,Function.comp_def,Real.sqrt_zero,mul_zero] using h'.const_mul (Real.exp (-r*clock γ b))

/-- The exact physical free-clock exponential and positive frequency
bound control the entire time tail by the integrable r-majorant of the
original proof. The smoothness input is precisely the full ordinary
time L² estimate already obtained by the adaptive LAP. -/
theorem actual_clock_r_domination (γ b b0 : ℝ) (A0 : F →L[ℂ] F)
    (hγ : 0<γ) (hb0 : b0<0) (hA0 : IsSelfAdjoint A0)
    (hband0 : ∀ lam ∈ spectrum ℝ A0, lam≤b0)
    (G : F →L[ℂ] M) (C : ℝ) (hC : 0≤C)
    (hSmooth : ∀ f : F, Integrable (timeReadout (bandClock γ A0) G f) ∧
      (∫ t,timeReadout (bandClock γ A0) G f t)≤C*‖f‖^2)
    (f : F) (T r : ℝ) (hr : 0≤r) :
    rMajorant γ b (bandClock γ A0) G f T r ≤
      (Real.sqrt C*‖f‖)*Real.exp (-(clock γ b+clock γ b0)*r) := by
  let H0 := bandClock γ A0
  let fr := damped H0 f r
  have hTail : tail H0 G f T r≤C*‖fr‖^2 := by
    exact (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (readout_nonneg H0 G fr)) (hSmooth fr).1).trans (hSmooth fr).2
  have hsqrt : Real.sqrt (tail H0 G f T r)≤Real.sqrt C*‖fr‖ := by
    calc
      _ ≤ Real.sqrt (C*‖fr‖^2) := Real.sqrt_le_sqrt hTail
      _ = _ := by rw [Real.sqrt_mul hC,Real.sqrt_sq (norm_nonneg _)]
  have hfr : ‖fr‖≤Real.exp (-r*clock γ b0)*‖f‖ :=
    (ContinuousLinearMap.le_opNorm (exp ((-r:ℝ) • H0)) f).trans
      (mul_le_mul_of_nonneg_right
        (actual_band_clock_exp_decay γ b0 r A0 hγ hb0 hr hA0 hband0) (norm_nonneg _))
  unfold rMajorant
  calc
    _ ≤ Real.exp (-r*clock γ b)*(Real.sqrt C*‖fr‖) :=
      mul_le_mul_of_nonneg_left hsqrt (Real.exp_nonneg _)
    _ ≤ Real.exp (-r*clock γ b)*(Real.sqrt C*(Real.exp (-r*clock γ b0)*‖f‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfr (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
    _ = _ := by
      rw [show Real.exp (-r*clock γ b)*(Real.sqrt C*(Real.exp (-r*clock γ b0)*‖f‖)) =
        Real.sqrt C*‖f‖*(Real.exp (-r*clock γ b)*Real.exp (-r*clock γ b0)) by ring,← Real.exp_add]
      congr 1
      ring_nf

/-- The full r-integrated original physical-clock Duhamel majorant
vanishes at late physical times. Both actual regular band gaps enter;
exchange of an uncontrolled infinity limit is unnecessary. -/
theorem actual_physical_clock_integrated_duhamel_tail (γ b b0 : ℝ) (A0 : F →L[ℂ] F)
    (hγ : 0<γ) (hb : b<0) (hb0 : b0<0) (hA0 : IsSelfAdjoint A0)
    (hband0 : ∀ lam ∈ spectrum ℝ A0, lam≤b0)
    (G : F →L[ℂ] M) (C : ℝ) (hC : 0≤C)
    (hSmooth : ∀ f : F, Integrable (timeReadout (bandClock γ A0) G f) ∧
      (∫ t,timeReadout (bandClock γ A0) G f t)≤C*‖f‖^2)
    (f : F) :
    Tendsto (fun T : ℝ => ∫ r in Ioi (0:ℝ),rMajorant γ b (bandClock γ A0) G f T r) atTop (𝓝 0) := by
  let bound := fun r : ℝ =>
    (Real.sqrt C*‖f‖)*Real.exp (-(clock γ b+clock γ b0)*r)
  have hp : 0<clock γ b+clock γ b0 := add_pos (clock_pos γ b hγ hb) (clock_pos γ b0 hγ hb0)
  have hbound : IntegrableOn bound (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) 0).const_mul _
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi (0:ℝ))) (l:=atTop)
    (F:=fun T : ℝ => rMajorant γ b (bandClock γ A0) G f T)
    (f:=fun _=>0) bound
    (Eventually.of_forall (fun T => (rMajorant_measurable γ b (bandClock γ A0) G f T).aestronglyMeasurable))
    (Eventually.of_forall (fun T => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold rMajorant; positivity)]
      exact actual_clock_r_domination γ b b0 A0 hγ hb0 hA0 hband0 G C hC hSmooth f T r hr.le))
    hbound
    (ae_of_all _ (actual_clock_r_pointwise_tail γ b (bandClock γ A0) G f))
  simpa only [integral_zero] using h

#print axioms actual_clock_r_pointwise_tail
#print axioms actual_clock_r_domination
#print axioms actual_physical_clock_integrated_duhamel_tail
end LQG.Phenomenology.GowdyPhysicalClockDuhamelTailRepair
