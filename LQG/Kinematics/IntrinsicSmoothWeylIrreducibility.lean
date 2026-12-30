import LQG.Kinematics.IntrinsicSmoothFluxVacuum
/-! The continuous finite holonomies together with geometrically realized
smooth surface smearings have scalar commutant on the actual AL Hilbert
space for the intrinsic finite-analytic-line path category. In particular
a closed reducing sector cannot be picked out by a nontrivial bounded
projection in the commutant. No Diff action or singular point flux is
among the required generators. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Candidate
open PL Translation Cylinders Surface
set_option backward.isDefEq.respectTransparency false

theorem smooth_weyl_commutant (T : Hilbert →L[ℂ] Hilbert)
    (hol : ∀ J f v, T (holMul J f v) = holMul J f (T v))
    (flux : ∀ c x (k : SmoothSmear) v, T (smoothU c x k v) = smoothU c x k (T v)) :
    T = mean (T (vac 1)) • ContinuousLinearMap.id ℂ Hilbert := by
  let z := mean (T (vac 1))
  have fix (c : Carrier) (x : ℝ) (k : SmoothSmear) : smoothU c x k (T (vac 1)) = T (vac 1) := by
    rw [←flux,smooth_vac]
  have t1 : T (vac 1) = z • vac 1 := ((intrinsic_fixed _).mp fix).trans (vac_scaled _)
  let D := T - z • ContinuousLinearMap.id ℂ Hilbert
  have sub : waves ≤ D.ker := by
    apply Submodule.span_le.mpr; rintro _ ⟨J,f,rfl⟩
    change T (packet J f) - z • packet J f = 0
    rw [←cyclic,hol,t1,map_smul,sub_self]
  have all := waves.topologicalClosure_minimal sub D.isClosed_ker
  rw [total] at all
  apply ContinuousLinearMap.ext
  intro v
  exact sub_eq_zero.mp (all (show v ∈ (⊤ : Submodule ℂ Hilbert) from trivial))
#print axioms smooth_weyl_commutant
end LQG.Kinematics.Graph.AnalyticLines.Candidate
