import LQG.Kinematics.CubicRefinement
import LQG.Kinematics.RefiningTowerLaw
/-! The three-dimensional dyadic cubic projective measure, not merely an
abstract extension schema. Independent Haar at each level, almost-sure
compatibility at every level simultaneously, and arbitrary spatial gauge
invariance. No isotropic full embedded-path-category theorem is claimed. -/
noncomputable section
namespace LQG.Kinematics.Graph.Cubic
open MeasureTheory
open LQG.Kinematics.Graph.Infinite (edgeLaw)
abbrev Config := Edge → SU2
abbrev History := ℕ → Config
def μ : Measure History := Tower.limit coarse_haar
instance cub_prob : IsProbabilityMeasure μ := Tower.probability coarse_haar
theorem marginal (n : ℕ) : MeasurePreserving (fun a : History => a n) μ (edgeLaw Edge) :=
  Tower.level_marginal coarse_haar n
theorem coherence : ∀ᵐ a ∂μ, ∀ n, a n = coarse (a (n+1)) := Tower.consistent_ae coarse_haar

/-- Gauge functions on the actual physical coordinates are allowed to be
arbitrary: at every level only countably many fixed group elements appear. -/
def transform (g : (Fin 3 → ℝ) → SU2) (a : History) (n : ℕ) : Config :=
  lattice.gauge (g ∘ physical n) (a n)
theorem all_gauge (g : (Fin 3 → ℝ) → SU2) : MeasurePreserving (transform g) μ μ := by
  have hg (n : ℕ) := Infinite.gauge lattice (g ∘ physical n)
  have ht : Measurable (transform g) := measurable_pi_iff.mpr fun n => (hg n).measurable.comp (measurable_pi_apply n)
  refine ⟨ht,Tower.unique coarse_haar _ ?_ ?_⟩
  · intro n
    refine ⟨measurable_pi_apply n,?_⟩
    rw [Measure.map_map (measurable_pi_apply n) ht]
    exact ((hg n).comp (marginal n)).map_eq
  · have ms : MeasurableSet {a : History | ∀ n, a n = coarse (a (n+1))} := by
      rw [Set.setOf_forall]; exact MeasurableSet.iInter (fun n => measurableSet_eq_fun (measurable_pi_apply n) (coarse_haar.measurable.comp (measurable_pi_apply (n+1))))
    apply (ae_map_iff ht.aemeasurable ms).2
    filter_upwards [coherence] with a H; intro n
    change lattice.gauge _ (a n) = coarse (lattice.gauge _ (a (n+1)))
    rw [coarse_gauge,← H n]
    congr 1; funext v; simp [Function.comp_def,physical_double]

def embedLevel (n : ℕ) : Lp ℂ 2 (edgeLaw Edge) →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (marginal n)
def pullCoarse : Lp ℂ 2 (edgeLaw Edge) →ₗᵢ[ℂ] Lp ℂ 2 (edgeLaw Edge) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ coarse_haar
theorem cylinder_compat (n : ℕ) (f : Lp ℂ 2 (edgeLaw Edge)) :
    embedLevel n f = embedLevel (n+1) (pullCoarse f) := by
  apply Lp.ext
  have H := (marginal (n+1)).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f coarse_haar)
  have A := Lp.coeFn_compMeasurePreserving f (marginal n)
  have B := Lp.coeFn_compMeasurePreserving (pullCoarse f) (marginal (n+1))
  have mid : (fun a : History => f (a n)) =ᵐ[μ] (fun a : History => f (coarse (a (n+1)))) := by
    filter_upwards [coherence] with a h
    exact congrArg f (h n)
  exact A.trans (mid.trans (H.symm.trans B.symm))

#print axioms marginal
#print axioms coherence
#print axioms all_gauge
#print axioms cylinder_compat
end LQG.Kinematics.Graph.Cubic
