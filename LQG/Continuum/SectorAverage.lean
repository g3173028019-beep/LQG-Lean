import LQG.Continuum.TopologicalSign
import LQG.Continuum.SignedVariation
/-! Any periodic lattice size: approximate the signed microscopic integral
by the cohomological center character integrated against the actual
absolute density, with a vanishing L¹ error relative to Z_abs. On the
favorable cutoff parity no condition on parity of side length remains. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology BigOperators
namespace LQG.Continuum.Sheet
open LQG.Kinematics.Graph LQG.Continuum.Cube MatrixClass Angular CenterResidue

def signedSectorMean (l:ℕ) (t:ℝ) (m:ℕ):ℝ:=
  (∫U:Config l,centerFactor t m U*absoluteWeight t m U ∂linkLaw l)/totalMass l t m
def sectorError (l:ℕ) (t:ℝ) (m:ℕ):ℝ:=
  (∫U:Config l,|signedWeight t m U-centerFactor t m U*absoluteWeight t m U| ∂linkLaw l)/totalMass l t m

theorem factor_measurable (l:ℕ) (t:ℝ) (m:ℕ):Measurable (centerFactor (l:=l) t m):=by
  let F:=fun U:Config l=>∑p:FaceIdx l,faceCount U p.1 (planes p.2).1 (planes p.2).2
  have hf:Measurable F:=Finset.measurable_sum _ fun p _=>count_measurable _ _ _
  have hsum (U:Config l):(F U:ZMod 2)=net (measured U):=by simp [F,faceCount,measured,net]
  have hset:MeasurableSet {U:Config l|net (measured U)=0}:=by
    have hc:{U:Config l|net (measured U)=0}=F ⁻¹' {n:ℕ|Even n}:=by
      ext U;change net (measured U)=0 ↔ Even (F U)
      rw [←hsum];exact ZMod.natCast_eq_zero_iff_even
    rw [hc];exact hf (Set.to_countable _).measurableSet
  exact measurable_const.ite hset measurable_const

theorem factor_integrable (l:ℕ) (t:ℝ) (m:ℕ):
    Integrable (fun U:Config l=>centerFactor t m U*absoluteWeight t m U) (linkLaw l):=by
  have hi:=total_integrable l t m
  apply hi.mono' ((factor_measurable l t m).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  apply Eventually.of_forall;intro U
  change |centerFactor t m U*absoluteWeight t m U| ≤ absoluteWeight t m U
  rw [abs_mul,factor_abs,one_mul,abs_of_nonneg (show 0 ≤ absoluteWeight t m U from abs_nonneg _)]

theorem integrated_sector {t:ℝ} (ht:t∈band) (h0:eta t≠0):
    ∀ᶠ m:ℕ in atTop,∀l:ℕ,0 ≤ sectorError l t m ∧
      sectorError l t m ≤ 2*defectFraction l (signThreshold t) t m:=by
  filter_upwards [topological_weight ht h0,eventually_ge_atTop (1:ℕ)] with m hg hm
  intro l
  have hi:=total_integrable l t m
  have hj:=signed_integrable l t m
  have hk:=factor_integrable l t m
  have hz:0 < totalMass l t m:=(floor_pos l m).trans_le (absolute_partition_lower hm ht)
  have hb:=measurable_defect l (signThreshold t)
  let B:=defect l (signThreshold t)
  have hdom (U:Config l):|signedWeight t m U-centerFactor t m U*absoluteWeight t m U| ≤
      2*B.indicator (absoluteWeight t m) U:=by
    by_cases hu:U∈B
    · rw [indicator_of_mem hu]
      have hh:=abs_sub (signedWeight t m U) (centerFactor t m U*absoluteWeight t m U)
      rw [abs_mul,factor_abs,one_mul,abs_of_nonneg (show 0 ≤ absoluteWeight t m U from abs_nonneg _)] at hh
      calc _ ≤ _:=hh
           _ = _:=by change |signedWeight t m U|+|signedWeight t m U|=2*|signedWeight t m U|;ring
    · rw [hg l U hu,sub_self,abs_zero,indicator_of_notMem hu,mul_zero]
  have he:=integral_mono (hj.sub hk).abs ((hi.indicator hb).const_mul 2) hdom
  rw [integral_const_mul] at he
  exact ⟨div_nonneg (integral_nonneg fun _=>abs_nonneg _) hz.le,
    (div_le_div_of_nonneg_right he hz.le).trans_eq (by unfold defectFraction restrictedMass;ring)⟩

theorem sector_mean_distance {l m:ℕ} {t:ℝ} (ht:t∈band) (hm:1 ≤ m):
    |signAverage l t m-signedSectorMean l t m| ≤ sectorError l t m:=by
  have hz:0 < totalMass l t m:=(floor_pos l m).trans_le (absolute_partition_lower hm ht)
  unfold signAverage signedSectorMean sectorError signedMass
  rw [←sub_div,abs_div,abs_of_pos hz,←integral_sub (signed_integrable l t m) (factor_integrable l t m)]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs hz.le

theorem any_size_sector_limit {t:ℝ} (ht:t∈band) (h0:eta t≠0) (L:ℕ→ℕ)
    (hV:Tendsto (fun m:ℕ=>(volumeSites (L m):ℝ)*log (m:ℝ)/(m:ℝ)) atTop (𝓝 0)):
    Tendsto (fun m:ℕ=>sectorError (L m) t m) atTop (𝓝 0) ∧
    Tendsto (fun m:ℕ=>signAverage (L m) t m-signedSectorMean (L m) t m) atTop (𝓝 0):=by
  have hp:=joint_concentration (threshold_lt_one h0) ht L hV
  have hc:=(integrated_sector ht h0).mono (fun m hm=>hm (L m))
  have he:Tendsto (fun m:ℕ=>sectorError (L m) t m) atTop (𝓝 0):=
    squeeze_zero' (hc.mono fun _ h=>h.1) (hc.mono fun _ h=>h.2) (by simpa using hp.const_mul 2)
  refine ⟨he,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simpa only [sub_zero,Real.norm_eq_abs] using squeeze_zero'
    (Eventually.of_forall (fun m:ℕ=>abs_nonneg (signAverage (L m) t m-signedSectorMean (L m) t m)))
    ((eventually_ge_atTop (1:ℕ)).mono fun m hm=>sector_mean_distance (l:=L m) ht hm) he

theorem favorable_sign {t:ℝ} (ht:t∈band) (p:ℕ) (hp:0 < fluxSign p*eta t) (L:ℕ→ℕ)
    (hV:Tendsto (fun m:ℕ=>(volumeSites (L m):ℝ)*log (m:ℝ)/(m:ℝ)) atTop (𝓝 0)):
    Tendsto (fun n:ℕ=>signAverage (L (parityCut p n)) t (parityCut p n)) atTop (𝓝 1):=by
  have h0:eta t≠0:=by intro h;rw [h,mul_zero] at hp;exact lt_irrefl _ hp
  have h:=(any_size_sector_limit ht h0 L hV).2.comp (cut_cofinal p)
  have hF (n:ℕ):cutoffPhase t (parityCut p n)=1:=by
    unfold cutoffPhase;rw [show fluxSign (parityCut p n)=fluxSign p from cut_sign p n];simp [polarity,not_lt.mpr hp.le]
  have hs (n l:ℕ) (hn:1 ≤ parityCut p n):signedSectorMean l t (parityCut p n)=1:=by
    have hx (U:Config l):centerFactor t (parityCut p n) U=1:=by simp [centerFactor,sectorFactor,hF]
    have hz:0 < totalMass l t (parityCut p n):=(floor_pos l _).trans_le (absolute_partition_lower hn ht)
    unfold signedSectorMean
    simp_rw [hx,one_mul]
    exact div_self hz.ne'
  apply (show Tendsto (fun n:ℕ=>(signAverage (L (parityCut p n)) t (parityCut p n)
    -signedSectorMean (L (parityCut p n)) t (parityCut p n))+1) atTop (𝓝 1) by simpa [Function.comp_def] using h.add_const 1).congr'
  filter_upwards [(cut_cofinal p).eventually_ge_atTop 1] with n hn
  rw [hs n _ hn];ring
#print axioms factor_measurable
#print axioms any_size_sector_limit
#print axioms favorable_sign
end LQG.Continuum.Sheet
