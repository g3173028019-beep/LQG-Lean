import LQG.Phenomenology.QuantumDensityInverseMoments

/-! # Threshold inverse form versus inverse operator domain
In the smallest positive-volume state, the first inverse moment of
each density edge equals 8. The exact logarithmic response prevents
the second inverse moments from being finite. Thus the inverse form
exists, but applying an inverse density observable to this state
does not give a normalizable vector. -/
namespace LQG.Phenomenology.DensityThreshold
open LQG.Phenomenology.DensityMeasure LQG.Phenomenology.DensityWeyl
open Real Filter Set MeasureTheory
open scoped Topology ENNReal
noncomputable section

def inverseSquareMoment (d:SpectralPoints→ℝ):ℝ≥0∞:=
  ∫⁻s,((ENNReal.ofReal (d s))⁻¹)^2 ∂measure

theorem jointly_positive:∀ᵐs:SpectralPoints ∂measure,(0:ℝ)<(s:ℝ) ∧ (s:ℝ)<1:=by
  have z (a:ℝ)(h:densityLaw {a}=0):∀ᵐs:SpectralPoints ∂measure,(s:ℝ)≠a:=by
    rw [ae_iff];unfold densityLaw at h;rw [Measure.map_apply measurable_subtypeVal (measurableSet_singleton a)] at h
    simpa only [not_not,Set.preimage,Set.mem_singleton_iff] using h
  filter_upwards [z 0 endpoints_null.1,z 1 endpoints_null.2] with s ha hb
  exact ⟨(spectral_interval s).1.lt_of_ne ha.symm,(spectral_interval s).2.lt_of_ne hb⟩

theorem real_inverse_first {d:SpectralPoints→ℝ}(hd:Continuous d)(hp:∀ᵐ s ∂measure,0<d s)(hm:inverseMoment d=8):
    Integrable (fun s=>1/d s) measure ∧ (∫s,1/d s ∂measure)=8:=by
  have hn:0≤ᵐ[measure] (fun s=>1/d s):=hp.mono (fun s hh=>one_div_nonneg.mpr hh.le)
  have ht:(∫⁻s,ENNReal.ofReal (1/d s) ∂measure)=8:=by
    rw [←hm];apply lintegral_congr_ae;filter_upwards [hp] with s hh;rw [one_div,ENNReal.ofReal_inv_of_pos hh]
  have hI:Integrable (fun s=>1/d s) measure:=⟨(measurable_const.div hd.measurable).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr (by rw [ht];norm_num)⟩
  refine ⟨hI,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hI.1,ht];norm_num

theorem first_vs_second {d:SpectralPoints→ℝ}(hd:Continuous d)(hn:∀s,0≤d s)
    (hp:∀ᵐs ∂measure,0<d s)(h1:inverseMoment d=8)(h2:inverseSquareMoment d≠∞):
    ∃C:ℝ,∀ e:ℝ,0<e → 8-(∫s,1/(d s+e) ∂measure)≤e*C:=by
  let f:=fun s:SpectralPoints=>(1/d s)^2
  have hp':0≤ᵐ[measure] f:=Eventually.of_forall (fun s=>sq_nonneg _)
  have hI:Integrable f measure:=by
    refine ⟨((measurable_const.div hd.measurable).pow_const 2).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp').mpr ?_⟩
    have h:(∫⁻s,ENNReal.ofReal (f s) ∂measure)=inverseSquareMoment d:=by
      apply lintegral_congr_ae;filter_upwards [hp] with s hs
      change ENNReal.ofReal ((1/d s)^2)=_
      rw [ENNReal.ofReal_pow (one_div_nonneg.mpr hs.le),one_div,ENNReal.ofReal_inv_of_pos hs]
    rw [h];exact lt_top_iff_ne_top.mpr h2
  refine ⟨∫s,f s ∂measure,?_⟩;intro e he
  have hpre:=real_inverse_first hd hp h1
  have hc:Continuous (fun s=>1/(d s+e)):=continuous_const.div₀ (hd.add continuous_const) (fun s=>(add_pos_of_nonneg_of_pos (hn s) he).ne')
  have hreg:=hc.integrable_of_hasCompactSupport (μ:=measure) (HasCompactSupport.of_compactSpace _)
  rw [←hpre.2,←integral_sub hpre.1 hreg,←integral_const_mul]
  apply integral_mono_ae (hpre.1.sub hreg) (hI.const_mul e)
  filter_upwards [hp] with s hs
  change 1/d s-1/(d s+e)≤e*(1/d s)^2
  field_simp [hs,he];nlinarith [sq_nonneg e]

theorem gap_log_zero:Tendsto (fun r:ℝ=>clearance r*logScale (r^2)) (𝓝[<] 1) (𝓝 0):=by
  have hi:Tendsto id (𝓝[<](1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have hz:=log_edge_factor.comp square_to_edge
  have h:=((((tendsto_const_nhds (x:=(1:ℝ))).sub hi).div ((hi.const_mul 4).mul (hi.const_add 1)) (by norm_num:4*(1:ℝ)*(1+1)≠0)).mul hz)
  norm_num at h;apply h.congr'
  filter_upwards [hi.eventually (lt_mem_nhds zero_lt_one)] with r hr
  change 0<r at hr
  change (1-r)/(4*r*(1+r))*((1-r^2)*logScale (r^2))=clearance r*logScale (r^2)
  unfold clearance;field_simp [hr,show 1+r≠0 by positivity];ring

theorem not_linear {A:ℕ→ℝ}(hcritical:Tendsto (fun n=>logScale ((approach n)^2)*(8-A n)) atTop (𝓝 16)):
    ¬∃C:ℝ,∀n:ℕ,8-A n≤regularizer n*C:=by
  rintro ⟨C,hC⟩
  have hz:=(gap_log_zero.comp approach_limit).mul_const C;rw [zero_mul] at hz
  have hpos:∀ᶠn in atTop,0<logScale ((approach n)^2):=((logScale_limit.comp square_to_edge).comp approach_limit).eventually_gt_atTop 0
  have bad:(16:ℝ)≤0:=le_of_tendsto_of_tendsto hcritical hz (by
    filter_upwards [hpos] with n hn
    change logScale ((approach n)^2)*(8-A n)≤clearance (approach n)*logScale ((approach n)^2)*C
    rw [approach_exact];nlinarith [mul_le_mul_of_nonneg_left (hC n) hn.le])
  linarith

theorem divergent_square_pair:
    inverseSquareMoment (fun s=>(s:ℝ))=∞ ∧ inverseSquareMoment (fun s=>1-(s:ℝ))=∞:=by
  constructor
  · by_contra h
    obtain ⟨C,hC⟩:=first_vs_second continuous_subtypeVal (fun s=>(spectral_interval s).1) (jointly_positive.mono (fun _ h=>h.1)) inverse_moments_pair.1 h
    have hcrit:Tendsto (fun n=>logScale ((approach n)^2)*(8-(∫s:SpectralPoints,1/((s:ℝ)+regularizer n) ∂measure))) atTop (𝓝 16):=by
      apply (pair_first_log.1.comp approach_limit).congr';filter_upwards with n;rw [(sampled_integrals n).1];simp
    exact not_linear hcrit ⟨C,fun n=>hC (regularizer n) (regularizer_pos n)⟩
  · by_contra h
    obtain ⟨C,hC⟩:=first_vs_second (continuous_const.sub continuous_subtypeVal) (fun s=>sub_nonneg.mpr (spectral_interval s).2) (jointly_positive.mono (fun _ h=>sub_pos.mpr h.2)) inverse_moments_pair.2 h
    have hcrit:Tendsto (fun n=>logScale ((approach n)^2)*(8-(∫s:SpectralPoints,1/((1-(s:ℝ))+regularizer n) ∂measure))) atTop (𝓝 16):=by
      apply (pair_first_log.2.comp approach_limit).congr';filter_upwards with n;rw [(sampled_integrals n).2];rfl
    exact not_linear hcrit ⟨C,fun n=>hC (regularizer n) (regularizer_pos n)⟩

end
end LQG.Phenomenology.DensityThreshold
#print axioms LQG.Phenomenology.DensityThreshold.divergent_square_pair
