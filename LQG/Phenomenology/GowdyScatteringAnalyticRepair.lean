import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Cauchy

/-!
Kernel-checked analytic limit steps of the scheme-A all-mode Gowdy scattering proof.
The assumptions below are the *local* graph/smoothness estimates of
notes/phenomenology/scheme-a-gowdy-adaptive-complete-scattering.md §§3–5, not
assumptions of wave-operator existence or completeness. The original operator
Mourre theorem and its hypothesis verification are not formalized in this file.
-/
namespace LQG.Phenomenology.GowdyScatteringAnalyticRepair

open Filter Set MeasureTheory
open scoped Topology

section Local
variable {H E : Type*} [MetricSpace H] [CompleteSpace H] [Norm E]

/-- The actual Bochner integral L²-tail bound of the weak Duhamel argument
implies a strong (continuous real time, not just a subsequence) wave limit. -/
theorem duhamel_tail_limit (u : ℝ → H) (g : ℝ → E) (C : ℝ)
    (hg : Integrable (fun t => ‖g t‖ ^ 2))
    (hD : ∀ t s : ℝ, t ≤ s → dist (u t) (u s) ^ 2 ≤
      C ^ 2 * ∫ r in Ioi t, ‖g r‖ ^ 2) :
    ∃ w : H, Tendsto u atTop (𝓝 w) := by
  have ht : Tendsto (fun t : ℝ => ∫ r in Ioi t, ‖g r‖ ^ 2) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (μ := volume) (f := fun r => ‖g r‖ ^ 2) tendsto_id
  have hb : Tendsto (fun t : ℝ => C ^ 2 * ∫ r in Ioi t, ‖g r‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C ^ 2)).mul ht
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have he : ∀ᶠ t : ℝ in atTop, C ^ 2 * ∫ r in Ioi t, ‖g r‖ ^ 2 < ε ^ 2 :=
    hb.eventually (gt_mem_nhds (sq_pos_of_pos hε))
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨N, ?_⟩
  intro n hn
  have hz : dist (u N) (u n) ^ 2 < ε ^ 2 :=
    (hD N n hn).trans_lt (hN N le_rfl)
  have hdist := sq_lt_sq.mp hz
  simpa only [abs_of_nonneg dist_nonneg, abs_of_pos hε, dist_comm] using hdist

/-- Compact-cutoff removal is a norm-vanishing error, not another weak
limit claim. This lemma transfers the proved local strong limit. -/
theorem remove_cutoff {u v : ℝ → H} {w : H}
    (hu : Tendsto u atTop (𝓝 w))
    (herr : Tendsto (fun t => dist (u t) (v t)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 w) :=
  hu.congr_dist herr
end Local

section Complete
variable {H K : Type*} [MetricSpace H] [CompleteSpace H]
  [MetricSpace K] [CompleteSpace K]

/-- The full AC space is complete, and the cutoff-supported AC vectors form
a dense subset of it. The comparison maps are contractions (unitary in lapse
time; projected unitary in the regular square-root clock). The dense local
limits extend to every vector by the uniform contraction bound. -/
theorem strong_limit_of_dense_contractions (U : ℝ → H → K) (D : Set H)
    (hD : Dense D)
    (hU : ∀ t x y, dist (U t x) (U t y) ≤ dist x y)
    (hloc : ∀ x ∈ D, ∃ w, Tendsto (fun t => U t x) atTop (𝓝 w)) :
    ∃ W : H → K, ∀ x, Tendsto (fun t => U t x) atTop (𝓝 (W x)) := by
  classical
  have hx : ∀ x : H, ∃ w, Tendsto (fun t => U t x) atTop (𝓝 w) := by
    intro x
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := hD.exists_dist_lt x (show 0 < ε / 4 by linarith)
    obtain ⟨w, hw⟩ := hloc y hy
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hw (ε/4) (by linarith)
    refine ⟨N, ?_⟩
    intro t ht s hs
    have hty := hU t x y
    have hsy := hU s x y
    have h₁ := dist_triangle (U t x) (U t y) (U s x)
    have h₂ := dist_triangle (U t y) w (U s x)
    have h₃ := dist_triangle w (U s y) (U s x)
    rw [dist_comm w (U s y), dist_comm (U s y) (U s x)] at h₃
    linarith [hN t ht, hN s hs]
  exact ⟨fun x => Classical.choose (hx x), fun x => Classical.choose_spec (hx x)⟩

/-- For the two projected comparison groups, the missing projection components
go to zero. The resulting forward and reverse wave limits are inverses;
the moving initial vector in the composition is controlled by contraction,
not an invalid interchange of two pointwise strong limits. -/
theorem reverse_wave_inverse (U : ℝ → H → K) (V : ℝ → K → H)
    (W : H → K) (Z : K → H)
    (hV : ∀ t x y, dist (V t x) (V t y) ≤ dist x y)
    (hU : ∀ x, Tendsto (fun t => U t x) atTop (𝓝 (W x)))
    (hZ : ∀ y, Tendsto (fun t => V t y) atTop (𝓝 (Z y)))
    (hdef : ∀ x, Tendsto (fun t => V t (U t x)) atTop (𝓝 x)) :
    Function.LeftInverse Z W := by
  intro x
  have he : Tendsto (fun t => dist (V t (W x)) (V t (U t x))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) (fun t => hV t _ _) 
    have h := tendsto_iff_dist_tendsto_zero.mp (hU x)
    simpa only [dist_comm] using h
  exact tendsto_nhds_unique ((hZ (W x)).congr_dist he) (hdef x)

/-- The limiting distance identities needed for the free and interacting
regular AC subspaces follow from pointwise strong convergence and the
true comparison distance limit (exact for the unprojected lapse group). -/
theorem wave_isometry (U : ℝ → H → K) (W : H → K)
    (hU : ∀ x, Tendsto (fun t => U t x) atTop (𝓝 (W x)))
    (hdist : ∀ x y, Tendsto (fun t => dist (U t x) (U t y))
      atTop (𝓝 (dist x y))) : Isometry W := by
  apply Isometry.of_dist_eq
  intro x y
  exact tendsto_nhds_unique ((hU x).dist (hU y)) (hdist x y)

/-- Full two-sided scattering on the actual regular AC subspaces, conditional
on the proved local analytic hypotheses: isometric bijection and an inverse
strong wave limit. No finite channel count, no spectral-point branch. -/
theorem complete_scattering_from_local_estimates
    (U : ℝ → H → K) (V : ℝ → K → H) (D : Set H) (D' : Set K)
    (hD : Dense D) (hD' : Dense D')
    (hU : ∀ t x y, dist (U t x) (U t y) ≤ dist x y)
    (hV : ∀ t x y, dist (V t x) (V t y) ≤ dist x y)
    (hlocal : ∀ x ∈ D, ∃ w, Tendsto (fun t => U t x) atTop (𝓝 w))
    (hlocal' : ∀ y ∈ D', ∃ z, Tendsto (fun t => V t y) atTop (𝓝 z))
    (hdef : ∀ x, Tendsto (fun t => V t (U t x)) atTop (𝓝 x))
    (hdef' : ∀ y, Tendsto (fun t => U t (V t y)) atTop (𝓝 y))
    (hdist : ∀ x y, Tendsto (fun t => dist (U t x) (U t y)) atTop (𝓝 (dist x y))) :
    ∃ (W : H → K) (Z : K → H), Isometry W ∧ Function.LeftInverse Z W ∧
      Function.RightInverse Z W ∧ Set.range W = Set.univ ∧
      (∀ x, Tendsto (fun t => U t x) atTop (𝓝 (W x))) ∧
      (∀ y, Tendsto (fun t => V t y) atTop (𝓝 (Z y))) := by
  obtain ⟨W, hW⟩ := strong_limit_of_dense_contractions U D hD hU hlocal
  obtain ⟨Z, hZ⟩ := strong_limit_of_dense_contractions V D' hD' hV hlocal'
  have hl := reverse_wave_inverse U V W Z hV hW hZ hdef
  have hr : Function.RightInverse Z W := reverse_wave_inverse V U Z W hU hZ hW hdef'
  refine ⟨W, Z, wave_isometry U W hW hdist, hl, hr, ?_, hW, hZ⟩
  exact Set.range_eq_univ.mpr hr.surjective
end Complete

#print axioms duhamel_tail_limit
#print axioms remove_cutoff
#print axioms strong_limit_of_dense_contractions
#print axioms reverse_wave_inverse
#print axioms wave_isometry
#print axioms complete_scattering_from_local_estimates
end LQG.Phenomenology.GowdyScatteringAnalyticRepair
