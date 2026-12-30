import LQG.Phenomenology.SolvableClockWDWStrongSampling

/-! # Explicit continuum incoming and outgoing pulse envelopes
The factor √N of the physical volume wave is not absorbed into a
time-dependent normalization. Both waveforms are Fourier transforms
of their genuine, signed gamma components on k>0. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.DensityWeyl LQG.Phenomenology.SpectralDomain LQG.Phenomenology.SolvableProb Complex Real Set Filter MeasureTheory
open scoped FourierTransform ComplexConjugate Topology
noncomputable section

def forwardData (f:ℝ→ℂ)(k:ℝ):ℂ:=(-2*I/(Real.pi:ℂ))*(k:ℂ)*gphase k*f k
def backwardData (f:ℝ→ℂ)(k:ℝ):ℂ:=(2*I/(Real.pi:ℂ))*(k:ℂ)*conj (gphase k)*f k
def waveEnvelope(u:ℝ→ℂ)(t:ℝ):ℂ:=∫k in Ioi (0:ℝ),branch t k*u k

theorem profile_int {f:ℝ→ℂ}(F:ResolvedInput f):
    Integrable (forwardData f) positiveAxis ∧ Integrable (backwardData f) positiveAxis:=by
  have C:Continuous gphase:=gphase_cont
  have A:AEStronglyMeasurable (forwardData f) positiveAxis:=
    (show Continuous (fun k:ℝ=>(-2*I/(π:ℂ))*(k:ℂ)*gphase k) by fun_prop).aestronglyMeasurable.mul F.meas
  have B:AEStronglyMeasurable (backwardData f) positiveAxis:=
    (show Continuous (fun k:ℝ=>(2*I/(π:ℂ))*(k:ℂ)*conj (gphase k)) by fun_prop).aestronglyMeasurable.mul F.meas
  constructor
  · apply (F.momentOne.const_mul ‖-2*I/(π:ℂ)‖).mono' A
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    simp only [forwardData,norm_mul,Complex.norm_real,Real.norm_of_nonneg hk.le] at *
    calc _≤‖-2*I/(π:ℂ)‖*k*1*‖f k‖:=by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gamma_unit_bound _) (mul_nonneg (norm_nonneg _) hk.le)) (norm_nonneg _)
         _=_:=by simp [norm_mul];ring
  · apply (F.momentOne.const_mul ‖2*I/(π:ℂ)‖).mono' B
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    simp only [backwardData,norm_mul,norm_conj,Complex.norm_real,Real.norm_of_nonneg hk.le] at *
    calc _≤‖2*I/(π:ℂ)‖*k*1*‖f k‖:=by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gamma_unit_bound _) (mul_nonneg (norm_nonneg _) hk.le)) (norm_nonneg _)
         _=_:=by simp [norm_mul];ring

theorem wave_as_fourier(u:ℝ→ℂ):waveEnvelope u=linearAmp ((Ioi (0:ℝ)).indicator u):=by
  funext s;rw [waveEnvelope,linearAmp,←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae;apply Eventually.of_forall;intro k
  by_cases h:k∈Ioi (0:ℝ) <;> simp [h]

theorem envelope_behaviour {u:ℝ→ℂ}(h:Integrable u positiveAxis):
    Continuous (waveEnvelope u) ∧ Tendsto (waveEnvelope u) atTop (𝓝 0) ∧
    Tendsto (waveEnvelope u) atBot (𝓝 0):=by
  rw [wave_as_fourier]
  have hi:Integrable ((Ioi (0:ℝ)).indicator u):=(integrable_indicator_iff measurableSet_Ioi).mpr h
  refine ⟨?_,linear_both _⟩
  have C:Continuous (𝓕 ((Ioi (0:ℝ)).indicator u)):=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  exact (funext (linear_fourier ((Ioi (0:ℝ)).indicator u))) ▸ C.comp (show Continuous (fun s:ℝ=> -s/(2*π)) by fun_prop)

private theorem merge_phase (x y k:ℝ):branch (x+y) k=branch x k*branch y k:=by
  unfold branch;rw [←Complex.exp_add];push_cast;congr 1;ring
private theorem reverse_phase (t k:ℝ):conj (branch t k)=branch (-t) k:=by
  unfold branch;rw [←Complex.exp_conj];simp

theorem traveling_identity {f:ℝ→ℂ}(F:ResolvedInput f)(s:ℝ)(n:ℕ):
    (siteWeight n:ℂ)*farPair f s n=
      waveEnvelope (forwardData f) (s+centerTime n)+waveEnvelope (backwardData f) (s-centerTime n):=by
  have ⟨a,b⟩:=profile_int F
  have h {u:ℝ→ℂ}(a:Integrable u positiveAxis)(s:ℝ):Integrable (fun k=>branch s k*u k) positiveAxis:=
    a.bdd_mul (c:=1) (by apply Measurable.aestronglyMeasurable;unfold branch;fun_prop) (Eventually.of_forall fun k=>(unit_branch s k).le)
  rw [farPair,←integral_const_mul,waveEnvelope,waveEnvelope,←integral_add (h a _) (h b _)]
  apply setIntegral_congr_fun measurableSet_Ioi;intro k _;dsimp only
  rw [farMode,show s-centerTime n=s+(-centerTime n) by ring,merge_phase,merge_phase]
  have E(z:ℂ):(z.im:ℂ)=I*(conj z-z)/2:=RCLike.im_eq_conj_sub z
  simp only [Complex.ofReal_mul,E,map_mul,reverse_phase,forwardData,backwardData]
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr (LQG.Phenomenology.DensityWeyl.weight_pos n).ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.traveling_identity
