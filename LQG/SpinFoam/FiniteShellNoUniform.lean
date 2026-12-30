import LQG.SpinFoam.BoostWeakEscape
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! No finite rank truncation (in particular any fixed finite booster
shell at k=0) gives a uniform-in-rapidity Hilbert-norm approximation to
this unitary principal-series orbit. This is NOT a statement that the
integrated booster sum or full spin-foam vertex fails to converge. -/
namespace LQG.SpinFoam.Boost
open MeasureTheory LightlikePort Filter
open scoped BigOperators InnerProductSpace Topology
noncomputable section

theorem truncated_limit (S:Submodule ℂ L2C) [FiniteDimensional ℂ S] :
    Tendsto (fun r:ℝ=>S.orthogonalProjectionOnto (moved r)) atTop (𝓝 0) := by
  let b:=stdOrthonormalBasis ℂ S
  simp_rw [b.orthogonalProjectionOnto_apply_eq_sum]
  simpa using tendsto_finsetSum Finset.univ (fun i _=>(weak_escape (b i:L2C)).smul_const (b i))

theorem lost_norm_sq (S:Submodule ℂ L2C) [FiniteDimensional ℂ S] (r:ℝ) :
    ‖moved r-S.starProjection (moved r)‖^2=Real.pi-‖S.orthogonalProjectionOnto (moved r)‖^2 := by
  have h:=Submodule.norm_sq_eq_add_norm_sq_starProjection (moved r) S
  have hsum:=S.starProjection_add_starProjection_orthogonal (moved r)
  have he : moved r-S.starProjection (moved r)=Sᗮ.starProjection (moved r) := by nth_rw 1 [←hsum];abel
  rw [he]
  rw [moved_norm,seed_norm] at h
  change Real.pi=‖S.orthogonalProjectionOnto (moved r)‖^2+‖Sᗮ.starProjection (moved r)‖^2 at h
  linarith

theorem no_uniform_finite_shell (S:Submodule ℂ L2C) [FiniteDimensional ℂ S] :
    Tendsto (fun r:ℝ=>‖moved r-S.starProjection (moved r)‖^2) atTop (𝓝 Real.pi) := by
  simp_rw [lost_norm_sq]
  simpa using (tendsto_const_nhds (x:=Real.pi)).sub ((truncated_limit S).norm.pow 2)

theorem eventually_misses (S:Submodule ℂ L2C) [FiniteDimensional ℂ S] {fraction:ℝ} (hf:fraction<1) :
    ∀ᶠ r in atTop,fraction*‖moved r‖^2<‖moved r-S.starProjection (moved r)‖^2 := by
  simp_rw [moved_norm,seed_norm]
  exact (no_uniform_finite_shell S).eventually_const_lt (by nlinarith [Real.pi_pos])

#print axioms truncated_limit
#print axioms no_uniform_finite_shell
end
end LQG.SpinFoam.Boost
