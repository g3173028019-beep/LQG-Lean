import LQG.Phenomenology.ThiemannDetectorAllStates
import LQG.Phenomenology.SolvableClockWDWConservedFlux

/-! # Integrated dwell time at a genuine volume site
The rows here are the explicit cosine/Haar rows of the two-region
mLQC-I modes, not the scattering multiplier from an exterior channel.
Finite total occupancy in the scalar clock is stronger than decay at
each temporal end. No isometry of the full original transform is used. -/
namespace LQG.Phenomenology.ThiemannQuantum
open Real Filter Set MeasureTheory LQG.Phenomenology.FlatFLRW
open LQG.Phenomenology.ClockReturn.WDW LQG.Phenomenology.SolvableProb
open scoped FourierTransform
noncomputable section

def siteCap (M:Model)(hi:Bool)(n:ℕ):ℝ:=
  |rowNorm n|*|rowCap M hi (TRFourier.harmonic n)|
def siteProduct (M:Model)(β:ℝ)(f:ℝ→ℂ)(n:ℕ)(k:ℝ):ℂ:=f k*physicalRow M β n k

theorem measured_row_caps (M:Model)(β:ℝ)(n:ℕ){k:ℝ}(K:0<k):
    ‖physicalRow M β n k‖≤siteCap M false n ∧
    k*‖physicalRow M β n k‖≤siteCap M true n:=by
  obtain ⟨A,B⟩:=full_row_cap M β (TRFourier.harmonic n) K
  rw [physicalRow,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  constructor
  · exact mul_le_mul_of_nonneg_left (A.trans (le_abs_self _)) (abs_nonneg _)
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (B.trans (le_abs_self _)) (abs_nonneg _)

theorem measured_product_L2 (M:Model)(β:ℝ)(n:ℕ){f:ℝ→ℂ}(F:MemLp f 2 momMeasure):
    MemLp (siteProduct M β f n) 2 momMeasure:=by
  have R:MemLp (physicalRow M β n) 2 momMeasure:=
    ((row_mem M β (TRFourier.harmonic n)).ofReal).const_mul (rowNorm n:ℂ)
  apply (F.norm.const_mul (siteCap M false n)).mono' (F.aestronglyMeasurable.mul R.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with k K
  rw [siteProduct,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (measured_row_caps M β n K).1 (norm_nonneg _)

private theorem desk_fourier (M:Model)(β:ℝ)(n:ℕ)(f:ℝ→ℂ)(s:ℝ):
    siteClock M β f n s=𝓕 ((Ioi (0:ℝ)).indicator (siteProduct M β f n)) (s/(-2*π)):=by
  rw [show s/(-2*π)= -s/(2*π) by ring,←linear_fourier,←wave_as_fourier]
  unfold siteClock waveEnvelope siteProduct
  apply integral_congr_ae;filter_upwards with k;congr 1
  unfold trClock SpectralDomain.branch;push_cast;ring_nf

theorem true_site_residence (M:Model)(β:ℝ)(n:ℕ){f:ℝ→ℂ}(F:MemLp f 2 momMeasure):
    Integrable (fun s=>‖siteClock M β f n s‖^2) ∧
    (∫s:ℝ,‖siteClock M β f n s‖^2)=
      (2*π)*(∫k,‖siteProduct M β f n k‖^2 ∂momMeasure):=by
  let g:=siteProduct M β f n
  let h:ℝ→ℂ:=(Ioi (0:ℝ)).indicator g
  have G:Integrable g momMeasure:=pair_int M β F n
  have H:Integrable h:=(integrable_indicator_iff measurableSet_Ioi).2 G
  have P:MemLp h 2 volume:=(memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2
    (measured_product_L2 M β n F)
  have W:MemLp (𝓕 h) 2 volume:=(Lp.memLp (𝓕 (P.toLp h))).congr (pointwise_to_L2 H P)
  have hw:=((memLp_two_iff_integrable_sq_norm W.aestronglyMeasurable).1 W).comp_div (by
    linarith only [Real.pi_pos] : -2*π ≠0)
  have clock(s:ℝ):siteClock M β f n s=𝓕 h (s/(-2*π)):=desk_fourier M β n f s
  simp_rw [clock]
  constructor
  · exact hw
  · calc _=(2*π)*(∫k:ℝ,‖𝓕 h k‖^2):=by
             rw [Measure.integral_comp_div (fun k:ℝ=>‖𝓕 h k‖^2),
               abs_of_neg (by linarith only [Real.pi_pos] : -2*π<0),smul_eq_mul];ring
         _=(2*π)*(∫k:ℝ,‖h k‖^2):=by rw [ordinary_mass H P]
         _=_:=by
           congr 1;rw [←integral_indicator measurableSet_Ioi]
           apply integral_congr_ae;filter_upwards with k
           by_cases K:k∈Ioi (0:ℝ)
           · simp [g,h,K]
           · simp [g,h,K]

/-- Common estimate specialized either to every k>0, or to k≥K via
the second row cap; the scalar-clock integral is over the entire line. -/
theorem bounded_residence (M:Model)(β:ℝ)(n:ℕ){f:ℝ→ℂ}(F:MemLp f 2 momMeasure)
    (A:ℝ)(H:∀ᵐ k ∂momMeasure,f k≠0→‖physicalRow M β n k‖≤A):
    (∫s:ℝ,‖siteClock M β f n s‖^2)≤
      (2*π)*A^2*(∫k,‖f k‖^2 ∂momMeasure):=by
  have p:=measured_product_L2 M β n F
  have B:(∫k,‖siteProduct M β f n k‖^2 ∂momMeasure)≤∫k,A^2*‖f k‖^2 ∂momMeasure:=by
    apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm p.aestronglyMeasurable).1 p)
      (((memLp_two_iff_integrable_sq_norm F.aestronglyMeasurable).1 F).const_mul _)
    filter_upwards [H] with k J
    by_cases e:f k=0
    · simp [siteProduct,e]
    rw [siteProduct,norm_mul,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (J e) 2) (sq_nonneg _)
  calc _=(2*π)*(∫k,‖siteProduct M β f n k‖^2 ∂momMeasure):=(true_site_residence M β n F).2
       _≤(2*π)*(∫k,A^2*‖f k‖^2 ∂momMeasure):=mul_le_mul_of_nonneg_left B (by positivity)
       _=_:=by rw [integral_const_mul];ring

theorem highpass_residence (M:Model)(β:ℝ)(n:ℕ){f:ℝ→ℂ}(F:MemLp f 2 momMeasure)
    {K:ℝ}(Kp:0<K)(H:∀ᵐ k ∂momMeasure,k<K→f k=0):
    (∫s:ℝ,‖siteClock M β f n s‖^2)≤
      (2*π)*(siteCap M true n/K)^2*(∫k,‖f k‖^2 ∂momMeasure):=by
  apply bounded_residence M β n F
  filter_upwards [H,ae_restrict_mem (μ:=volume) measurableSet_Ioi] with k e p nz
  have v:K≤k:=le_of_not_gt (fun h=>nz (e h))
  rw [le_div_iff₀ Kp,mul_comm]
  exact (mul_le_mul_of_nonneg_right v (norm_nonneg _)).trans (measured_row_caps M β n p).2

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.true_site_residence
#print axioms LQG.Phenomenology.ThiemannQuantum.highpass_residence
