import LQG.Phenomenology.SolvableClockImpulseVector

/-! # The clock impulses lie in the closed span of the physical volume modes
Sharp saturation of Bessel for these continuum test states is enough: any
component outside the lattice subspace would make the observed norm strictly
smaller. No spectral-completeness hypothesis enters the projection. -/
namespace LQG.Phenomenology.ClockReturn.Spectral
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.ClockReturn.Dirichlet
open Real Complex Filter Set MeasureTheory Submodule
open scoped Topology InnerProductSpace
noncomputable section

abbrev volumeSpan:Submodule ℂ Spe:=(span ℂ (range eigenmode)).topologicalClosure

theorem impulse_in_span (s:ℝ):sineKet s∈volumeSpan:=by
  let x:=sineKet s
  have hmode (j:ℕ):eigenmode j∈volumeSpan:=(span ℂ (range eigenmode)).le_topologicalClosure (subset_span (mem_range_self j))
  have hinner(j:ℕ):inner ℂ (eigenmode j) (volumeSpan.starProjection x)=inner ℂ (eigenmode j) x:=by
    have H:=Submodule.inner_right_of_mem_orthogonal (hmode j) (volumeSpan.sub_starProjection_mem_orthogonal x)
    rw [inner_sub_right,sub_eq_zero] at H;exact H.symm
  have H:=modes_orthonormal.tsum_inner_products_le (volumeSpan.starProjection x)
  simp_rw [hinner] at H;rw [saturated] at H
  apply (volumeSpan.mem_iff_norm_starProjection _).mpr
  exact le_antisymm (volumeSpan.norm_starProjection_apply_le x) ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp H)

theorem supported_positive:∀ᵐ k ∂physicalMeasure,0<k:=by
  rw [physicalMeasure,ae_withDensity_iff (by unfold firstWeight;fun_prop)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk;exact fun _=>hk

theorem measure_finite:IsFiniteMeasure physicalMeasure:=by
  have h:Integrable (fun _ :ℝ=>(1:ℝ)) physicalMeasure:=by
    have H:=(memLp_two_iff_integrable_sq_norm (mode_mem 0).aestronglyMeasurable).mp (mode_mem 0)
    simpa [modal,show statePoly 0=1 from rfl] using H
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp h

theorem perpendicular_sine {g:Spe}(hg:g∈volumeSpanᗮ)(s:ℝ):
    (∫k,(sineProbe s k:ℂ)*g k ∂physicalMeasure)=0:=by
  have H:=Submodule.inner_right_of_mem_orthogonal (impulse_in_span s) hg
  rw [L2.inner_def] at H;rw [←H];apply integral_congr_ae
  filter_upwards [(probe_mem s).coeFn_toLp] with k hk
  rw [RCLike.inner_apply,show sineKet s k=(sineProbe s k:ℂ) from hk];simp [mul_comm]

end
end LQG.Phenomenology.ClockReturn.Spectral
#print axioms LQG.Phenomenology.ClockReturn.Spectral.impulse_in_span
