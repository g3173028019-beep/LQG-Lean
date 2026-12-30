import LQG.Continuum.ForbiddenFlux
import LQG.Continuum.SectorAverage
/-! Integrated four-dimensional global flux selection in the actual
(unfactorized) SU(2) lattice-Haar ensemble. All 28 nonorthogonal flux
labels together lose mass: here volume is allowed to increase. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped BigOperators Topology
namespace LQG.Continuum.Sheet.Twist
open LQG.Kinematics.Graph LQG.Continuum.Cube LQG.Continuum.CenterResidue
def rawFlux {l:ℕ} (U:Config l) (i j:Dir):ℕ:=
  ∑ y∈Finset.range (l+1),∑ x∈Finset.range (l+1),faceCount U (grid l i j x y) i j
def rawPf {l:ℕ} (U:Config l):ℕ:=rawFlux U 0 1*rawFlux U 2 3+
  rawFlux U 0 2*rawFlux U 1 3+rawFlux U 0 3*rawFlux U 1 2
theorem raw_cast {l:ℕ} (U:Config l) (i j:Dir):(rawFlux U i j:F)=flux (asLinks U) i j:=by
  simp [rawFlux,flux,rectangleFlux,rowFlux,bitFace,faceCount]
theorem raw_measurable (l:ℕ) (i j:Dir):Measurable (fun U:Config l=>rawFlux U i j):=
  Finset.measurable_sum _ (fun y _=>Finset.measurable_sum _ fun x _=>count_measurable _ _ _)
theorem forbidden_measurable (l:ℕ):MeasurableSet (forbidden l):=by
  have hm:Measurable (rawPf (l:=l)):=(((raw_measurable l 0 1).mul (raw_measurable l 2 3)).add
    ((raw_measurable l 0 2).mul (raw_measurable l 1 3))).add ((raw_measurable l 0 3).mul (raw_measurable l 1 2))
  have he (U:Config l):(rawPf U:F)=fluxPf (asLinks U):=by simp [rawPf,fluxPf,pf,raw_cast]
  have hs:forbidden l=rawPf ⁻¹' {n:ℕ|¬Even n}:=by
    ext U;change fluxPf (asLinks U)≠0 ↔ ¬Even (rawPf U)
    rw [←he];exact not_congr ZMod.natCast_eq_zero_iff_even
  rw [hs];exact hm (Set.to_countable _).measurableSet

def forbiddenMass (l:ℕ) (t:ℝ) (m:ℕ):ℝ:=
  (∫U,(forbidden l).indicator (absoluteWeight t m) U ∂linkLaw l)/totalMass l t m
def signedRelative (l:ℕ) (t:ℝ) (m:ℕ):ℝ:=
  (∫U,(forbidden l).indicator (signedWeight t m) U ∂linkLaw l)/totalMass l t m
def signedForbidden (l:ℕ) (t:ℝ) (m:ℕ):ℝ:=
  (∫U,(forbidden l).indicator (signedWeight t m) U ∂linkLaw l)/signedMass l t m

theorem forbidden_control {l m:ℕ} {a t:ℝ} (hm:1 ≤ m) (ht:t∈band) (hs:forbidden l ⊆ defect l a):
    0 ≤ forbiddenMass l t m ∧ forbiddenMass l t m ≤ defectFraction l a t m:=by
  have hp:0 ≤ totalMass l t m:=(floor_pos l m).le.trans (absolute_partition_lower hm ht)
  refine ⟨div_nonneg (integral_nonneg (fun U=>(indicator_nonneg fun _ _=>abs_nonneg _) U)) hp,
    div_le_div_of_nonneg_right ?_ hp⟩
  apply integral_mono ((total_integrable l t m).indicator (forbidden_measurable l))
    ((total_integrable l t m).indicator (measurable_defect l a))
  intro U;by_cases hu:U∈forbidden l
  · simp [indicator_of_mem hu,indicator_of_mem (hs hu)]
  · rw [indicator_of_notMem hu];exact (indicator_nonneg fun _ _=>abs_nonneg _) U

theorem joint_flux_selection {t:ℝ} (ht:t∈band) (L:ℕ→ℕ)
    (hV:Tendsto (fun m:ℕ=>(volumeSites (L m):ℝ)^2*log (m:ℝ)/(m:ℝ)) atTop (𝓝 0)):
    Tendsto (fun m:ℕ=>forbiddenMass (L m) t m) atTop (𝓝 0):=by
  obtain ⟨c,hc,hu,hs⟩:=forbidden_subset
  have h:∀ᶠ m:ℕ in atTop,0≤forbiddenMass (L m) t m ∧ forbiddenMass (L m) t m≤defectFraction (L m) (movingCut (L m) c) t m:=
    (eventually_ge_atTop (1:ℕ)).mono fun m hm=>forbidden_control hm ht (hs (L m))
  exact squeeze_zero' (h.mono fun m he=>he.1) (h.mono fun m he=>he.2) (moving_concentration ht hc hu L hV)

theorem fixed_flux_selection {t:ℝ} (ht:t∈band) (l:ℕ):Tendsto (forbiddenMass l t) atTop (𝓝 0):=by
  obtain ⟨c,hc,_,hs⟩:=forbidden_subset
  exact squeeze_zero' ((eventually_ge_atTop (1:ℕ)).mono fun _ hm=>(forbidden_control hm ht (hs l)).1)
    ((eventually_ge_atTop (1:ℕ)).mono fun _ hm=>(forbidden_control hm ht (hs l)).2)
    (finite_lattice_concentration (cut_lt l hc) ht l)

theorem signed_dominated (l m:ℕ) (t:ℝ):|signedRelative l t m|≤forbiddenMass l t m:=by
  have hp:0 ≤ totalMass l t m:=integral_nonneg fun _=>abs_nonneg _
  unfold signedRelative forbiddenMass;rw [abs_div,abs_of_nonneg hp]
  apply div_le_div_of_nonneg_right _ hp
  apply abs_integral_le_integral_abs.trans_eq
  apply integral_congr_ae
  apply Eventually.of_forall;intro U;by_cases h:U∈forbidden l
  · simp only [indicator_of_mem h];rfl
  · simp [indicator_of_notMem h]

theorem signed_from_ratio {t:ℝ} (ht:t∈band) {L M:ℕ→ℕ} (hm:Tendsto M atTop atTop)
    (hA:Tendsto (fun n:ℕ=>forbiddenMass (L n) t (M n)) atTop (𝓝 0))
    (hS:Tendsto (fun n:ℕ=>signAverage (L n) t (M n)) atTop (𝓝 1)):
    Tendsto (fun n:ℕ=>signedForbidden (L n) t (M n)) atTop (𝓝 0):=by
  have hR:Tendsto (fun n:ℕ=>signedRelative (L n) t (M n)) atTop (𝓝 0):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero,Real.norm_eq_abs] using squeeze_zero (fun n:ℕ=>abs_nonneg (signedRelative (L n) t (M n)))
      (fun n=>signed_dominated (L n) (M n) t) hA
  have h:=hR.div hS (by norm_num:(1:ℝ)≠0)
  rw [zero_div] at h
  apply h.congr';filter_upwards [hm.eventually_ge_atTop 1] with n hn
  have hz:0<totalMass (L n) t (M n):=(floor_pos _ _).trans_le (absolute_partition_lower hn ht)
  dsimp [signedRelative,signAverage,signedForbidden]
  field_simp [hz.ne']
#print axioms joint_flux_selection
#print axioms fixed_flux_selection
#print axioms signed_from_ratio
end LQG.Continuum.Sheet.Twist
