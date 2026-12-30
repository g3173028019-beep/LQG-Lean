import LQG.Canonical.ChangingSpinSpineComparison
import LQG.Canonical.ChangingSpinPoissonDomination

/-! Measure (not just resolvent) consequences along every finite level of the
all-minus spine. Every Borel event is controlled by the bare-state law; this
is not an assertion that the bare graph is cyclic for the entire tree. -/
namespace LQG.Canonical.ChangingSpinTree.SpineGreen
noncomputable section
open MeasureTheory Set Filter Finset Metric PoissonOrder
open scoped Topology
theorem geom_bound {s:ℂ} (hs:‖s‖≤1) (n:ℕ) : ‖geom s n‖≤(n:ℝ)+1:=by
  induction n with
  | zero=>simp [geom]
  | succ n ih=>
    rw [geom_succ]
    have h:=norm_add_le (geom s n) (s^(2*(n+1)))
    rw [norm_pow] at h;push_cast
    linarith only [h,ih,pow_le_one₀ (norm_nonneg s) hs (n:=2*(n+1))]
theorem uniform_im (g c r:ℝ) (hr:0<r) (n:ℕ):
    (sol g c r hr n (spine n)).im≤((n:ℝ)+1)/dn:=by
  have dp:0<dn:=by unfold dn;positivity
  apply (le_div_iff₀ dp).mpr
  have e:=Complex.im_le_norm (sol g c r hr n (spine n))
  rw [diagonal,norm_mul] at e
  have ge:=geom_bound (rho_strict g c r hr).le n
  have dm:=rho_strict g c r hr;rw [rho_norm] at dm
  calc
    _≤(dn*‖m g c r hr‖)*‖geom (rho g c r hr) n‖:=by
      nlinarith only [mul_le_mul_of_nonneg_right e dp.le]
    _≤1*‖geom (rho g c r hr) n‖:=mul_le_mul_of_nonneg_right dm.le (norm_nonneg _)
    _≤_:=by simpa using ge
theorem mu_spine_volume (g:ℝ) (n:ℕ) (μ:Measure ℝ) [IsFiniteMeasure μ]
    (h:WordLaw.StieltjesAt g (spine n) μ) :
    μ≤ENNReal.ofReal (((n:ℝ)+1)/dn) • (volume:Measure ℝ):=by
  rw [Measure.le_iff']; intro s
  apply subset_dom μ (by unfold dn;positivity) s
  intro x _;filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨u,hu,eu⟩:=h x r hr
  have U:=unique g (by simp [spectralZ,(show 0<r from hr).ne']) (solves g x r hr n) hu
  change (∫t,poisson x r t ∂μ)≤_
  rw [←eu,←U];exact uniform_im g x r hr n
theorem physical_spine_ac (g:ℝ) (n:ℕ):∃μ:ProbabilityMeasure ℝ, WordLaw.StieltjesAt g (spine n) μ ∧ (μ:Measure ℝ)≪volume:=by
  obtain ⟨μ,h⟩:=WordLaw.exists_law g (spine n)
  exact ⟨μ,h,Measure.absolutelyContinuous_of_le_smul (mu_spine_volume g n μ h)⟩
#print axioms physical_spine_ac
end
end LQG.Canonical.ChangingSpinTree.SpineGreen
