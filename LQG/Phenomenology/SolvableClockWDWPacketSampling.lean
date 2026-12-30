import LQG.Phenomenology.SolvableClockWDWLatticeRows

/-! # Quantitative comparison for bona fide positive-frequency packets
A polynomially weighted L¹ condition controls integrated matching. This
contains C¹ profiles compactly supported inside k>0, but does not require
smoothness. All clocks have the same bound. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Spectral LQG.Phenomenology.ClockReturn.Dirichlet LQG.Phenomenology.DensityWeyl LQG.Phenomenology.SpectralDomain LQG.Phenomenology.SolvableProb Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

abbrev positiveAxis:Measure ℝ:=volume.restrict (Ioi (0:ℝ))
structure ResolvedInput(f:ℝ→ℂ):Prop where
  physical : MemLp f 2 physicalMeasure
  meas : AEStronglyMeasurable f positiveAxis
  momentOne : Integrable (fun k:ℝ=>k*‖f k‖) positiveAxis
  momentTwo : Integrable (fun k:ℝ=>k^2*‖f k‖) positiveAxis

def packetMoment(f:ℝ→ℂ):ℝ:=∫k,k^2*‖f k‖ ∂positiveAxis
def discrepancy(n:ℕ)(k:ℝ):ℝ:=rawMode n k-farMode n k

private theorem model_cont (n:ℕ):Continuous (farMode n):=by
  have h:=gphase_cont;unfold farMode branch;fun_prop
private theorem actual_meas(n:ℕ):Measurable (rawMode n):=by unfold rawMode firstWeight;fun_prop
private theorem disc_meas(n:ℕ):Measurable (discrepancy n):=(actual_meas n).sub (model_cont n).measurable

private theorem sample_int {f:ℝ→ℂ}(F:ResolvedInput f)(n:ℕ):
    Integrable (fun k:ℝ=>(discrepancy n k:ℂ)*f k) positiveAxis ∧
    Integrable (fun k:ℝ=>(farMode n k:ℂ)*f k) positiveAxis:=by
  constructor
  · apply (F.momentTwo.const_mul (rowScale n)).mono' ((Complex.continuous_ofReal.measurable.comp (disc_meas n)).aestronglyMeasurable.mul F.meas)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    simp only [Pi.mul_apply,Function.comp_apply];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right (mode_error n hk) (norm_nonneg (f k))).trans_eq;ring
  · apply (F.momentOne.const_mul (4/(π*siteWeight n))).mono' ((Complex.continuous_ofReal.comp (model_cont n)).aestronglyMeasurable.mul F.meas)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    simp only [Pi.mul_apply,Function.comp_apply];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right (far_bound n hk) (norm_nonneg _)).trans_eq;ring

private theorem phased_int {u:ℝ→ℂ}(h:Integrable u positiveAxis)(s:ℝ):
    Integrable (fun k=>branch s k*u k) positiveAxis:=
  h.bdd_mul (c:=1) (by apply Measurable.aestronglyMeasurable;unfold branch;fun_prop) (Eventually.of_forall fun k=>(unit_branch s k).le)

theorem discrepancy_integral {f:ℝ→ℂ}(F:ResolvedInput f)(s:ℝ)(n:ℕ):
    latticePair f s n-farPair f s n=∫k,branch s k*((discrepancy n k:ℂ)*f k) ∂positiveAxis:=by
  have ⟨d,b⟩:=sample_int F n
  have D:=phased_int d s;have B:=phased_int b s
  have E:latticePair f s n=(∫k,branch s k*((discrepancy n k:ℂ)*f k) ∂positiveAxis)+farPair f s n:=by
    unfold farPair;rw [←integral_add D B];apply integral_congr_ae
    apply Eventually.of_forall;intro k;dsimp [latticePair,discrepancy];push_cast;ring
  rw [E,add_sub_cancel_right]

theorem sampled_error {f:ℝ→ℂ}(F:ResolvedInput f)(s:ℝ)(n:ℕ):
    ‖latticePair f s n-farPair f s n‖≤rowScale n*packetMoment f:=by
  rw [discrepancy_integral F,packetMoment,←integral_const_mul]
  apply norm_integral_le_of_norm_le (F.momentTwo.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [norm_mul,unit_branch,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_right (mode_error n hk) (norm_nonneg _)).trans_eq;ring

theorem sample_at_both_ends {f:ℝ→ℂ}(F:ResolvedInput f)(n:ℕ):
    Tendsto (fun s=>latticePair f s n-farPair f s n) atTop (𝓝 0) ∧
    Tendsto (fun s=>latticePair f s n-farPair f s n) atBot (𝓝 0):=by
  let d:=fun k:ℝ=>(discrepancy n k:ℂ)*f k
  have e:(fun s=>latticePair f s n-farPair f s n)=linearAmp ((Ioi (0:ℝ)).indicator d):=by
    funext s;rw [discrepancy_integral F,linearAmp,←integral_indicator measurableSet_Ioi]
    apply integral_congr_ae;apply Eventually.of_forall;intro k
    by_cases h:k∈Ioi (0:ℝ) <;> simp [h,d]
  rw [e];exact linear_both _

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.sampled_error
#print axioms LQG.Phenomenology.ClockReturn.WDW.sample_at_both_ends
