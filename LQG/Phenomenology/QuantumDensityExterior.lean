import LQG.Phenomenology.QuantumDensityPhysicalSheet
import LQG.Phenomenology.QuantumDensitySpectralMeasure

/-! # The exterior, real resolvent and its finite threshold response
For real q in (−1,1)\\{0}, the volume-site Weyl ratio has modulus at
most 8. The estimate uses the actual Wallis coefficients and does not
postulate regularity of a spectral distribution at either threshold. -/
namespace LQG.Phenomenology.DensityMeasure
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityWeyl
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def realExpansion (n:ℕ)(w:ℝ):ℝ:=∑' k:ℕ,DensityWeyl.weight n k*w^k

theorem positive_series {w:ℝ}(hw:0≤w)(h1:w<1)(n:ℕ):
    Summable (fun k:ℕ=>DensityWeyl.weight n k*w^k):=by
  apply (summable_geometric_of_lt_one hw h1).of_nonneg_of_le
  · intro k;exact mul_nonneg (mul_nonneg (wallis_bounds _).1.le (wallis_bounds _).1.le) (pow_nonneg hw _)
  · intro k;have h:DensityWeyl.weight n k≤1:=(mul_le_mul_of_nonneg_right (wallis_bounds _).2 (wallis_bounds _).1.le).trans (by simpa using (wallis_bounds k).2)
    simpa using mul_le_mul_of_nonneg_right h (pow_nonneg hw k)

theorem exterior_expand (n:ℕ)(w:ℝ):expansion n 0 (w:ℂ)=(realExpansion n w:ℂ):=by
  rw [realExpansion,Complex.ofReal_tsum];unfold expansion
  apply tsum_congr;intro k;simp [coeff,DensityWeyl.weight]

theorem exterior_ratio {w:ℝ}(hw:0≤w)(h1:w<1):
    0<realExpansion 0 w ∧ 0≤realExpansion 1 w ∧ realExpansion 1 w≤realExpansion 0 w:=by
  have hp (n k:ℕ):0≤DensityWeyl.weight n k*w^k:=mul_nonneg (mul_nonneg (wallis_bounds _).1.le (wallis_bounds _).1.le) (pow_nonneg hw _)
  have hs (n:ℕ):=positive_series hw h1 n
  refine ⟨?_,tsum_nonneg (hp 1),?_⟩
  · have h:DensityWeyl.weight 0 0*w^0≤realExpansion 0 w:=(hs 0).le_tsum 0 (fun k _=>hp 0 k)
    exact (by simpa [DensityWeyl.weight] using mul_pos (wallis_bounds 0).1 (wallis_bounds 0).1 : 0<DensityWeyl.weight 0 0*w^0).trans_le h
  · apply (hs 1).tsum_mono (hs 0);intro k
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hw _);unfold DensityWeyl.weight
    exact mul_le_mul_of_nonneg_right (by simpa [Nat.add_comm] using (wallis_desc k).le) (wallis_bounds _).1.le

theorem real_outside_resolvent (z:ℝ)(hz:∀s:SpectralPoints,z≠(s:ℝ)):
    (z:ℂ)∈resolventSet ℂ dimensionlessDensity:=by
  rw [spectrum.mem_resolventSet_iff,←spectrum.notMem_iff,←density_selfadjoint.spectrumRestricts.algebraMap_image]
  rintro ⟨r,hr,hi⟩
  exact hz ⟨r,hr⟩ (Complex.ofReal_injective hi.symm)

def outsideKernel (z:ℝ)(hz:∀s:SpectralPoints,z≠(s:ℝ)):C(SpectralPoints,ℝ):=
  ⟨fun s=>1/(z-(s:ℝ)),continuous_const.div₀ (continuous_const.sub continuous_subtypeVal) (fun s=>sub_ne_zero.mpr (hz s))⟩

theorem outside_operator (z:ℝ)(hz:∀s:SpectralPoints,z≠(s:ℝ)):
    resolvent dimensionlessDensity (z:ℂ)=calculus (outsideKernel z hz):=by
  let t:=(ContinuousMap.id ℝ).restrict (spectrum ℝ dimensionlessDensity)
  have ht:calculus t=dimensionlessDensity:=calculus_id
  have hh:((z • (1:C(SpectralPoints,ℝ)))-t)*outsideKernel z hz=1:=by
    ext s;change (z*1-(s:ℝ))*(1/(z-(s:ℝ)))=1;simp [sub_ne_zero.mpr (hz s)]
  have h:=congrArg (fun f:C(SpectralPoints,ℝ)=>calculus f) hh
  simp only [map_sub,map_smul,map_one,map_mul,ht] at h
  apply (spectrum.resolvent_eq_iff_mul_left_eq_one (real_outside_resolvent z hz)).mpr
  rw [Algebra.algebraMap_eq_smul_one,Complex.coe_smul];exact h

theorem outside_law (z:ℝ)(hz:∀s:SpectralPoints,z≠(s:ℝ)):
    (siteResponse (z:ℂ)).re=∫s:SpectralPoints,1/(z-(s:ℝ)) ∂measure:=by
  rw [siteResponse,outside_operator z hz];exact (law_continuous (outsideKernel z hz)).symm

theorem exterior_bound {r:ℝ}(hr:r≠0)(h1:|r|<1)(he:energy (r:ℂ)∈resolventSet ℂ dimensionlessDensity):
    ‖siteResponse (energy (r:ℂ))‖≤8:=by
  have hq:‖(r:ℂ)‖<1:=by simpa using h1
  have h0:(r:ℂ)≠0:=by exact_mod_cast hr
  have hv:=resolvent_site h0 hq he
  change siteResponse (energy (r:ℂ))=_ at hv
  rw [hv,←Complex.ofReal_pow,exterior_expand,exterior_expand]
  have hs:r^2<1:=by simpa only [sq_abs,one_pow] using pow_lt_pow_left₀ h1 (abs_nonneg r) (n:=2) (by decide)
  obtain ⟨ha,hb,hc⟩:=exterior_ratio (sq_nonneg r) hs
  rw [norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,Complex.norm_real,Complex.norm_real]
  simp only [Real.norm_eq_abs,abs_of_pos ha,abs_of_nonneg hb]
  apply (div_le_iff₀ ha).mpr;nlinarith [mul_le_mul_of_nonneg_right h1.le hb]

end
end LQG.Phenomenology.DensityMeasure
#print axioms LQG.Phenomenology.DensityMeasure.outside_law
#print axioms LQG.Phenomenology.DensityMeasure.exterior_bound
