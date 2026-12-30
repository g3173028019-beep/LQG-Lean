import LQG.Canonical.ChangingSpinSpineDensity
import LQG.Canonical.ChangingSpinPoissonBand
namespace LQG.Canonical.ChangingSpinTree.SpineGreen
noncomputable section
open MeasureTheory Set Filter Finset Metric PoissonOrder
open scoped Topology
theorem mu_spine_bare (g:ℝ) (n:ℕ) (μ ν:Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h:WordLaw.StieltjesAt g (spine n) μ) (j:Stieltjes g ν) :
    μ≤ENNReal.ofReal (((n:ℝ)+1)^2) • ν:=by
  let K:=((n:ℝ)+1)^2
  have hK:0≤K:=sq_nonneg _
  have aμ:=Measure.absolutelyContinuous_of_le_smul (mu_spine_volume g n μ h)
  have aν:=bare_ac g ν j
  haveI:IsLocallyFiniteMeasure (ENNReal.ofReal K •ν):=
    ν.isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
  rw [Measure.le_iff'];intro s
  apply ball_compare μ (ENNReal.ofReal K •ν) s
  intro x _;filter_upwards [self_mem_nhdsWithin] with r hr
  change 0<r at hr
  let a:=x-r;let b:=x+r;have lt:a<b:=by dsimp [a,b];linarith
  have B:=band_compare μ ν aμ aν (K:=K) lt (fun k c _=>
    poisson_compare g n μ ν h j c _ (LQG.Phenomenology.DensityInversion.height_pos k))
  have cm:μ (Ioo a b)=μ (Icc a b):=measure_congr (Ioo_ae_eq_Icc' (aμ (measure_singleton a)) (aμ (measure_singleton b)))
  have cn:ν (Ioo a b)=ν (Icc a b):=measure_congr (Ioo_ae_eq_Icc' (aν (measure_singleton a)) (aν (measure_singleton b)))
  rw [Real.closedBall_eq_Icc,Measure.smul_apply,smul_eq_mul]
  change μ (Icc a b)≤ENNReal.ofReal K*ν (Icc a b)
  rw [←cm,←cn]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK];exact B
theorem physical_spine (g:ℝ) (n:ℕ) :
    ∃μ ν:ProbabilityMeasure ℝ,WordLaw.StieltjesAt g (spine n) μ ∧ Stieltjes g ν ∧
    (μ:Measure ℝ)≤ENNReal.ofReal (((n:ℝ)+1)^2) • (ν:Measure ℝ) ∧
    (μ:Measure ℝ)≪volume:=by
  obtain ⟨μ,h⟩:=WordLaw.exists_law g (spine n)
  obtain ⟨ν,j,_⟩:=physical_bare_law g
  exact ⟨μ,ν,h,j,mu_spine_bare g n μ ν h j,Measure.absolutelyContinuous_of_le_smul (mu_spine_volume g n μ h)⟩
#print axioms mu_spine_bare
#print axioms physical_spine
end
end LQG.Canonical.ChangingSpinTree.SpineGreen
