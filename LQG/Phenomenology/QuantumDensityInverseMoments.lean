import LQG.Phenomenology.QuantumDensityEdgeResponse
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Exact inverse-density susceptibilities in the volume-ground site
True Stieltjes transforms at the exterior points lead, by monotone
convergence, to the two positive spectral form moments
∫ s⁻¹dμ=8 and ∫ (1−s)⁻¹dμ=8. At a zero energy numerator these are
interpreted as +∞, not Lean's totalized real reciprocal. -/
namespace LQG.Phenomenology.DensityThreshold
open LQG.Phenomenology.DensityMeasure LQG.Phenomenology.DensityWeyl
open Real Filter Set MeasureTheory
open scoped Topology ENNReal
noncomputable section

def approach (n:ℕ):ℝ:=1-1/((n:ℝ)+2)
def regularizer (n:ℕ):ℝ:=1/(4*((n:ℝ)+1)*((n:ℝ)+2))

theorem regularizer_pos (n:ℕ):0<regularizer n:=by unfold regularizer;positivity
theorem regularizer_anti:Antitone regularizer:=by
  intro n m h;apply one_div_le_one_div_of_le (by positivity) _
  have h':(n:ℝ)≤m:=by exact_mod_cast h
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem approach_exact (n:ℕ):clearance (approach n)=regularizer n:=by
  have h:approach n=((n:ℝ)+1)/((n:ℝ)+2):=by unfold approach;field_simp;ring
  rw [h];unfold clearance regularizer;field_simp [show (n:ℝ)+1≠0 by positivity,show (n:ℝ)+2≠0 by positivity];ring

theorem approach_limit:Tendsto approach atTop (𝓝[<] 1):=by
  have h0:Tendsto (fun n:ℕ=>1/((n:ℝ)+2)) atTop (𝓝 0):=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(2:ℝ)))).const_div_atTop 1
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · change Tendsto (fun n:ℕ=>1-1/((n:ℝ)+2)) atTop (𝓝 1)
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub h0
  · apply Eventually.of_forall;intro n;change 1-1/((n:ℝ)+2)<1;exact sub_lt_self _ (by positivity)

theorem regularizer_limit:Tendsto regularizer atTop (𝓝 0):=by
  have h1:=(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have h2:=((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(2:ℝ)))).const_div_atTop 1
  have h:=(h1.mul h2).const_mul (1/4:ℝ);simp only [mul_zero] at h
  apply h.congr';filter_upwards with n
  change (1/4:ℝ)*(1/((n:ℝ)+1)*(1/((n:ℝ)+2)))=regularizer n;unfold regularizer;field_simp

def inverseMoment (d:SpectralPoints→ℝ):ℝ≥0∞:=
  ∫⁻s,(ENNReal.ofReal (d s))⁻¹ ∂measure

theorem inverse_moment_limit (d:SpectralPoints→ℝ)(hd:Continuous d)(hn:∀s,0≤d s):
    Tendsto (fun n:ℕ=>ENNReal.ofReal (∫s:SpectralPoints,1/(d s+regularizer n) ∂measure)) atTop (𝓝 (inverseMoment d)):=by
  let f:=fun n:ℕ=>fun s:SpectralPoints=>(ENNReal.ofReal (d s+regularizer n))⁻¹
  have hc (n:ℕ):Continuous (fun s:SpectralPoints=>1/(d s+regularizer n)):=continuous_const.div₀ (hd.add continuous_const)
    (fun s=>(add_pos_of_nonneg_of_pos (hn s) (regularizer_pos n)).ne')
  have he (n:ℕ)(s:SpectralPoints):ENNReal.ofReal (1/(d s+regularizer n))=f n s:=by
    rw [one_div,ENNReal.ofReal_inv_of_pos (add_pos_of_nonneg_of_pos (hn s) (regularizer_pos n))]
  have hm:Tendsto (fun n=>∫⁻s,f n s ∂measure) atTop (𝓝 (inverseMoment d)):=by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n;have h:(fun s=>ENNReal.ofReal (1/(d s+regularizer n)))=f n:=funext (he n)
      rw [←h];exact (ENNReal.continuous_ofReal.comp (hc n)).aemeasurable
    · apply Eventually.of_forall;intro s n m h
      exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (regularizer_anti h)))
    · apply Eventually.of_forall;intro s;apply tendsto_inv_iff.mpr
      have hh:=(tendsto_const_nhds (x:=d s)).add regularizer_limit;rw [add_zero] at hh
      exact (ENNReal.continuous_ofReal.tendsto _).comp hh
  apply hm.congr';filter_upwards with n
  rw [ofReal_integral_eq_lintegral_ofReal ((hc n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall (fun s=>one_div_nonneg.mpr (add_nonneg (hn s) (regularizer_pos n).le)))]
  exact lintegral_congr (fun s=>(he n s).symm)

theorem sampled_integrals (n:ℕ):
    (∫s:SpectralPoints,1/((s:ℝ)+regularizer n) ∂measure)= -lowerResponse (approach n) ∧
    (∫s:SpectralPoints,1/((1-(s:ℝ))+regularizer n) ∂measure)=upperResponse (approach n):=by
  let e:=regularizer n
  have he:0<e:=regularizer_pos n
  have h₀ (s:SpectralPoints):-e≠(s:ℝ):=((neg_lt_zero.mpr he).trans_le (spectral_interval s).1).ne
  have h₁ (s:SpectralPoints):1+e≠(s:ℝ):=((spectral_interval s).2.trans_lt (by linarith)).ne'
  obtain ⟨h0,h1⟩:=And.intro (outside_law (-e) h₀) (outside_law (1+e) h₁)
  constructor
  · rw [lowerResponse,approach_exact,h0,←integral_neg]
    apply integral_congr_ae (Eventually.of_forall (fun s=>?_))
    change 1/((s:ℝ)+e)= -(1/(-e-(s:ℝ)));rw [show -e-(s:ℝ)= -((s:ℝ)+e) by ring];rw [div_neg,neg_neg]
  · rw [upperResponse,approach_exact,h1]
    apply integral_congr_ae (Eventually.of_forall (fun s=>?_));congr 1;ring

theorem inverse_moments_pair:
    inverseMoment (fun s=>(s:ℝ))=8 ∧ inverseMoment (fun s=>1-(s:ℝ))=8:=by
  have h₀:=inverse_moment_limit (fun s=>(s:ℝ)) continuous_subtypeVal (fun s=>(spectral_interval s).1)
  have h₁:=inverse_moment_limit (fun s=>1-(s:ℝ)) (continuous_const.sub continuous_subtypeVal) (fun s=>sub_nonneg.mpr (spectral_interval s).2)
  have hl:=(pair_limits.1.comp approach_limit).neg
  rw [neg_neg] at hl
  have hu:=pair_limits.2.comp approach_limit
  constructor
  · apply tendsto_nhds_unique h₀;convert ((ENNReal.continuous_ofReal.tendsto _).comp hl).congr' (Eventually.of_forall (fun n=>congrArg ENNReal.ofReal (sampled_integrals n).1.symm)) using 1;norm_num
  · apply tendsto_nhds_unique h₁;convert ((ENNReal.continuous_ofReal.tendsto _).comp hu).congr' (Eventually.of_forall (fun n=>congrArg ENNReal.ofReal (sampled_integrals n).2.symm)) using 1;norm_num

end
end LQG.Phenomenology.DensityThreshold
#print axioms LQG.Phenomenology.DensityThreshold.inverse_moments_pair
