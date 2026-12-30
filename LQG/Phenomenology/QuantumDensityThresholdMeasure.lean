import LQG.Phenomenology.QuantumDensityWindows
import LQG.Phenomenology.QuantumDensityExterior

/-! # Endpoint control for the actual cyclic density measure
The real outside-band Weyl response is bounded uniformly up to both
thresholds. Positivity of the true Stieltjes measure turns this into a
bound on the mass of either endpoint, hence zero mass in the limit.
Together with the whole open-band spectral-window theorem, the cyclic
spectral probability is globally absolutely continuous. -/
namespace LQG.Phenomenology.DensityMeasure
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityWeyl
open Complex Real Filter Set MeasureTheory
open scoped Topology ENNReal
noncomputable section

theorem absolute_exterior (z:ℝ)(hz:∀s:SpectralPoints,z≠(s:ℝ))
    (hside:(∀s:SpectralPoints,(s:ℝ)<z)∨(∀s:SpectralPoints,z<(s:ℝ))):
    (∫s:SpectralPoints,|outsideKernel z hz s| ∂measure)≤‖siteResponse (z:ℂ)‖:=by
  let f:=outsideKernel z hz
  have h:(siteResponse (z:ℂ)).re=∫s,f s ∂measure:=outside_law z hz
  apply le_trans _ (Complex.abs_re_le_norm (siteResponse (z:ℂ)))
  rw [h]
  rcases hside with hside|hside
  · have hn (s:SpectralPoints):0≤f s:=one_div_nonneg.mpr (sub_nonneg.mpr (hside s).le)
    rw [abs_of_nonneg (integral_nonneg hn)]
    exact (integral_congr_ae (Eventually.of_forall (fun s=>abs_of_nonneg (hn s)))).le
  · have hn (s:SpectralPoints):f s≤0:=one_div_nonpos.mpr (sub_nonpos.mpr (hside s).le)
    rw [abs_of_nonpos (integral_nonpos hn),←integral_neg]
    exact (integral_congr_ae (Eventually.of_forall (fun s=>abs_of_nonpos (hn s)))).le

theorem exterior_atom_bound (a z:ℝ)(ha:z≠a)(hz:∀s:SpectralPoints,z≠(s:ℝ))
    (hside:(∀s:SpectralPoints,(s:ℝ)<z)∨(∀s:SpectralPoints,z<(s:ℝ))):
    densityLaw.real {a}≤|z-a| *‖siteResponse (z:ℂ)‖:=by
  let S:Set SpectralPoints:=(fun s:SpectralPoints=>(s:ℝ)) ⁻¹' {a}
  have hS:MeasurableSet S:=measurable_subtypeVal (measurableSet_singleton a)
  let f:=outsideKernel z hz
  have hf:Integrable (fun s=>|f s|) measure:=f.continuous.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb:(1/|z-a|)*measure.real S≤∫s in S,|f s| ∂measure:=by
    apply setIntegral_ge_of_const_le_real hS (measure_ne_top _ _) _ hf.integrableOn
    intro s hs
    have he:(s:ℝ)=a:=hs
    change _≤|1/(z-(s:ℝ))|;rw [he,abs_div,abs_one]
  have hall:=hb.trans ((setIntegral_le_integral hf (Eventually.of_forall (fun s=>abs_nonneg (f s)))).trans (absolute_exterior z hz hside))
  have htag:densityLaw.real {a}=measure.real S:=by unfold densityLaw Measure.real;rw [Measure.map_apply measurable_subtypeVal (measurableSet_singleton a)]
  rw [htag];have hh : 0 < |z-a| :=abs_pos.mpr (sub_ne_zero.mpr ha)
  apply (div_le_iff₀ hh).mp _ |>.trans_eq (mul_comm _ _)
  convert hall using 1;ring

def clearance (r:ℝ):ℝ:=(1-r)^2/(4*r)

theorem exterior_threshold_pair {r:ℝ}(hr:0<r)(h1:r<1):
    densityLaw.real {0}≤clearance r*8 ∧ densityLaw.real {1}≤clearance r*8:=by
  let e:=clearance r
  have he:0<e:=div_pos (sq_pos_of_pos (sub_pos.mpr h1)) (by positivity)
  have hneg (s:SpectralPoints):-e<(s:ℝ):=(neg_lt_zero.mpr he).trans_le (spectral_interval s).1
  have hpos (s:SpectralPoints):(s:ℝ)<1+e:=(spectral_interval s).2.trans_lt (by linarith)
  have E1:energy (r:ℂ)=((-e:ℝ):ℂ):=by unfold energy joukowski e clearance;push_cast;field_simp;ring
  have E2:energy ((-r:ℝ):ℂ)=((1+e:ℝ):ℂ):=by unfold energy joukowski e clearance;push_cast;field_simp;ring
  have hR1:=real_outside_resolvent (-e) (fun s=>(hneg s).ne)
  have hR2:=real_outside_resolvent (1+e) (fun s=>(hpos s).ne')
  have hg₁:=exterior_bound hr.ne' (by simpa [abs_of_pos hr] using h1) (by rwa [E1])
  have hg₂:=exterior_bound (neg_ne_zero.mpr hr.ne') (by simpa [abs_of_pos hr] using h1) (by rwa [E2])
  rw [E1] at hg₁;rw [E2] at hg₂
  have h₀:=exterior_atom_bound 0 (-e) (by linarith) (fun s=>(hneg s).ne) (Or.inr hneg)
  have h₁:=exterior_atom_bound 1 (1+e) (by linarith) (fun s=>(hpos s).ne') (Or.inl hpos)
  rw [sub_zero,abs_neg,abs_of_pos he] at h₀
  rw [show 1+e-1=e by ring,abs_of_pos he] at h₁
  exact ⟨h₀.trans (mul_le_mul_of_nonneg_left hg₁ he.le),h₁.trans (mul_le_mul_of_nonneg_left hg₂ he.le)⟩

theorem endpoints_null:densityLaw {0}=0 ∧ densityLaw {1}=0:=by
  let l:=𝓝[<](1:ℝ)
  have hi:Tendsto id l (𝓝 (1:ℝ)):=tendsto_id.mono_left nhdsWithin_le_nhds
  have he:Tendsto (fun r=>clearance r*8) l (𝓝 0):=by
    have h:=(((((show Tendsto (fun _:ℝ=>(1:ℝ)) l (𝓝 1) from tendsto_const_nhds)).sub hi).pow 2).div (hi.const_mul 4) (by norm_num:4*(1:ℝ)≠0)).mul_const 8
    simpa [clearance] using h
  have hp:∀ᶠ r in l,0<r:=hi.eventually (lt_mem_nhds zero_lt_one)
  have hh:∀ᶠ r in l,r<1:=self_mem_nhdsWithin
  have hm:∀ᶠ r in l,densityLaw.real {0}≤clearance r*8 ∧ densityLaw.real {1}≤clearance r*8:=by
    filter_upwards [hp,hh] with r hr hh;exact exterior_threshold_pair hr hh
  constructor
  · exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm (ge_of_tendsto he (hm.mono (fun _ h=>h.1))) (measureReal_nonneg))
  · exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm (ge_of_tendsto he (hm.mono (fun _ h=>h.2))) (measureReal_nonneg))

theorem full_band_ac:densityLaw ≪ (volume:Measure ℝ):=by
  have hout:densityLaw ((Icc (0:ℝ) 1)ᶜ)=0:=by
    unfold densityLaw;rw [Measure.map_apply measurable_subtypeVal measurableSet_Icc.compl]
    rw [show (fun s:SpectralPoints=>(s:ℝ)) ⁻¹' (Icc (0:ℝ) 1)ᶜ=∅ by ext s;simp [spectral_interval s]]
    exact measure_empty
  intro A hA
  have hi:=open_band_ac hA;rw [Measure.restrict_apply' measurableSet_Ioo] at hi
  apply measure_mono_null (t:=(A∩Ioo 0 1)∪{0}∪{1}∪(Icc 0 1)ᶜ) _ (measure_union_null (measure_union_null (measure_union_null hi endpoints_null.1) endpoints_null.2) hout)
  intro t ht
  by_cases h:t∈Icc (0:ℝ) 1
  · rcases h.1.eq_or_lt with h₀|h₀
    · exact Or.inl (Or.inl (Or.inr h₀.symm))
    rcases h.2.eq_or_lt with h₁|h₁
    · exact Or.inl (Or.inr h₁)
    exact Or.inl (Or.inl (Or.inl ⟨ht,h₀,h₁⟩))
  · exact Or.inr h

end
end LQG.Phenomenology.DensityMeasure
#print axioms LQG.Phenomenology.DensityMeasure.endpoints_null
#print axioms LQG.Phenomenology.DensityMeasure.full_band_ac
