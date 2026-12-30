import LQG.Phenomenology.QuantumDensitySoftEdges
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Full normalized Born law on arbitrary Borel sets
The positive interior line is extended by zero, including both soft
edges. Agreement on strictly interior windows, absence of endpoint
mass and a nested band exhaustion identify the two measures, not only
their real-interval integrals. -/
namespace LQG.Phenomenology.DensityFlux
open LQG.Phenomenology.DensityWeyl LQG.Phenomenology.DensityMeasure LQG.Phenomenology.DensityInversion
open Real Filter Set MeasureTheory
open scoped Topology ENNReal
noncomputable section

def profile:ℝ→ℝ:=(Ioo (0:ℝ) 1).indicator lineShape
def weighted:Measure ℝ:=volume.withDensity (fun x=>ENNReal.ofReal (profile x))

theorem profile_nonnegative (x:ℝ):0≤profile x:=by
  by_cases h:x∈Ioo (0:ℝ) 1
  · rw [profile,Set.indicator_of_mem h];exact (line_strictly_positive h.1 h.2).le
  · simp [profile,h]

theorem profile_inside {x:ℝ}(hx:0<x)(h1:x<1):profile x=lineShape x:=by exact Set.indicator_of_mem (show x∈Ioo (0:ℝ) 1 from ⟨hx,h1⟩) _

theorem shape_vanishes:
    Tendsto lineShape (𝓝[>](0:ℝ)) (𝓝 0) ∧ Tendsto lineShape (𝓝[<](1:ℝ)) (𝓝 0):=by
  have hl:Tendsto (fun x:ℝ=> -Real.log x) (𝓝[>] 0) atTop:=tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hh:Tendsto (fun x:ℝ=>Real.log x^2) (𝓝[>] 0) atTop:=(hl.atTop_mul_atTop₀ hl).congr' (Eventually.of_forall (fun _=>by change -_* -_= _^2;ring))
  constructor
  · apply (density_soft_edges.1.div_atTop hh).congr'
    filter_upwards [hh.eventually_gt_atTop 0] with x h;exact mul_div_cancel_right₀ _ h.ne'
  · have hn:=hh.comp DensityThreshold.one_sub_to_zero;apply (density_soft_edges.2.div_atTop hn).congr'
    filter_upwards [hn.eventually_gt_atTop 0] with x h;exact mul_div_cancel_right₀ _ h.ne'

theorem profile_continuous:Continuous profile:=by
  apply continuous_iff_continuousAt.mpr;intro x
  rcases lt_trichotomy x 0 with h|rfl|hx
  · have H:∀ᶠt in 𝓝 x,profile t=0:= (gt_mem_nhds h).mono (fun t ht=>Set.indicator_of_notMem (show t∉Ioo 0 1 from fun hh=>ht.not_gt hh.1) _)
    change Tendsto profile _ _;rw [show profile x=0 from H.self_of_nhds];exact tendsto_const_nhds.congr' (H.mono (fun _ hh=>hh.symm))
  · rw [continuousAt_iff_continuous_left'_right'];change Tendsto profile _ _ ∧ Tendsto profile _ _;rw [show profile 0=0 by simp [profile]]
    constructor
    · apply tendsto_const_nhds.congr';filter_upwards [self_mem_nhdsWithin] with t ht;exact (Set.indicator_of_notMem (show t∉Ioo 0 1 from fun h=>(show t<0 from ht).not_gt h.1) _).symm
    · exact shape_vanishes.1.congr' (lower_window.mono (fun _ h=>(profile_inside h.1 h.2).symm))
  · rcases lt_trichotomy x 1 with h|rfl|h
    · change Tendsto profile _ _;rw [profile_inside hx h];apply (line_continuous hx h).tendsto.congr';filter_upwards [Ioo_mem_nhds hx h] with t ht;exact (profile_inside ht.1 ht.2).symm
    · rw [continuousAt_iff_continuous_left'_right'];change Tendsto profile _ _ ∧ Tendsto profile _ _;rw [show profile 1=0 by simp [profile]]
      constructor
      · apply shape_vanishes.2.congr';filter_upwards [DensityThreshold.one_sub_to_zero.eventually lower_window] with t ht
        exact (profile_inside (by linarith [ht.2]) (by linarith [ht.1])).symm
      · apply tendsto_const_nhds.congr';filter_upwards [self_mem_nhdsWithin] with t ht;exact (Set.indicator_of_notMem (show t∉Ioo 0 1 from fun h=>h.2.not_gt ht) _).symm
    · have H:∀ᶠt in 𝓝 x,profile t=0:= (lt_mem_nhds h).mono (fun t ht=>Set.indicator_of_notMem (show t∉Ioo 0 1 from fun hh=>hh.2.not_gt ht) _)
      change Tendsto profile _ _;rw [show profile x=0 from H.self_of_nhds];exact tendsto_const_nhds.congr' (H.mono (fun _ hh=>hh.symm))

theorem interior_restriction {a b:ℝ}(ha:0<a)(hb:b<1):densityLaw (Ioc a b)=weighted (Ioc a b):=by
  by_cases h:a<b
  · have hs:densityLaw {b}=0:=full_band_ac (measure_singleton b)
    have htag:=measured_line_shape ha h hb
    rw [intervalIntegral.integral_of_le h.le] at htag
    have hh:(∫x in Ioc a b,lineShape x)=(∫x in Ioc a b,profile x):=integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono (fun x hx=>(profile_inside (ha.trans hx.1) (hx.2.trans_lt hb)).symm))
    rw [hh] at htag;rw [←measure_congr (Ioo_ae_eq_Ioc' hs),←ofReal_measureReal (measure_ne_top densityLaw (Ioo a b)),htag]
    rw [weighted,withDensity_apply _ measurableSet_Ioc,ofReal_integral_eq_lintegral_ofReal
      (profile_continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (Eventually.of_forall profile_nonnegative)]
  · rw [Ioc_eq_empty h];simp

theorem band_concentrated:
    (∀ᵐx ∂densityLaw,x∈Ioo (0:ℝ) 1) ∧ (∀ᵐx ∂weighted,x∈Ioo (0:ℝ) 1):=by
  constructor
  · rw [ae_iff];change densityLaw (Ioo (0:ℝ) 1)ᶜ=0
    rw [densityLaw,Measure.map_apply measurable_subtypeVal measurableSet_Ioo.compl]
    apply ae_iff.mp
    filter_upwards [site_ne_ae 0,site_ne_ae 1] with s h₀ h₁
    exact ⟨(spectral_interval s).1.lt_of_ne h₀.symm,(spectral_interval s).2.lt_of_ne h₁⟩
  · rw [ae_iff];change weighted (Ioo (0:ℝ) 1)ᶜ=0
    rw [weighted,withDensity_apply _ measurableSet_Ioo.compl]
    apply lintegral_eq_zero_of_ae_eq_zero;filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with x hx
    simp [profile,show x∉Ioo (0:ℝ) 1 from hx]

theorem densityLaw_eq_withDensity:densityLaw=weighted:=by
  apply Measure.ext_of_Ioc;intro a b hab
  let W:=fun n:ℕ=>Ioc (height n) (1-height n)
  have hsmall:Antitone height:=by intro i j hij;apply one_div_le_one_div_of_le (by positivity);exact_mod_cast Nat.add_le_add_right hij 1
  have hh:Tendsto height atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have H:Monotone (fun n=>W n∩Ioc a b):=by
    intro i j hij x hx;exact ⟨⟨(hsmall hij).trans_lt hx.1.1,hx.1.2.trans (sub_le_sub_left (hsmall hij) 1)⟩,hx.2⟩
  have hcov:(⋃n,W n∩Ioc a b)=Ioo 0 1∩Ioc a b:=by
    ext x;constructor
    · rintro ⟨_,⟨n,rfl⟩,⟨h₁,h₂⟩,hm⟩
      exact ⟨⟨(height_pos n).trans h₁,h₂.trans_lt (sub_lt_self _ (height_pos n))⟩,hm⟩
    · rintro ⟨⟨h₀,h₁⟩,hm⟩
      obtain ⟨n,hn⟩:=((hh.eventually (gt_mem_nhds h₀)).and (hh.eventually (gt_mem_nhds (sub_pos.mpr h₁)))).exists
      exact mem_iUnion.mpr ⟨n,⟨hn.1,by linarith [hn.2]⟩,hm⟩
  have hW (n:ℕ):densityLaw (W n∩Ioc a b)=weighted (W n∩Ioc a b):=by
    unfold W;rw [Ioc_inter_Ioc];apply interior_restriction
    · exact (height_pos n).trans_le (le_max_left _ _)
    · exact (min_le_left _ _).trans_lt (sub_lt_self _ (height_pos n))
  have h: densityLaw (⋃n,W n∩Ioc a b)=weighted (⋃n,W n∩Ioc a b):=by rw [H.measure_iUnion,H.measure_iUnion];simp_rw [hW]
  rw [hcov,Measure.measure_inter_eq_of_ae band_concentrated.1,Measure.measure_inter_eq_of_ae band_concentrated.2] at h;exact h

end
end LQG.Phenomenology.DensityFlux
#print axioms LQG.Phenomenology.DensityFlux.densityLaw_eq_withDensity
