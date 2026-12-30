import LQG.Canonical.VarALMismatch
import LQG.Geometry.FourVolumeRegularizations

/-! Exact matrix-valued inverse-volume entering the local Euclidean
test. Lewandowski's graph-projective RS convention is independent of
edge tangents; no corresponding invariance of the AL operator is used. -/
namespace LQG.Canonical.VarTetra.Realized
noncomputable section
open Matrix Finset Filter Topology
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.FourGaussGrasp LQG.Geometry.FourVolumeRegularizations
open RSInverse ALCones
theorem four_triples (n:E→ℕ) (w:SpinBasis n→ℂ) (r:ℝ)
    (hg:gauss (geomLegs n) w) (hq:g012 n*ᵥw=(r:ℂ) •w):
    ∀k,grasp (geomLegs n) (tri k)*ᵥw=((chirality k*r:ℝ):ℂ) •w:=by
  obtain ⟨a,b,c⟩:=actual_four_relations n w hg
  change grasp (geomLegs n) (0,1,2)*ᵥw=(r:ℂ) •w at hq
  rw [hq] at a b c
  intro k
  fin_cases k
  · simpa [tri,chirality] using c
  · simpa [tri,chirality] using b
  · simpa [tri,chirality] using a
  · simpa [tri,chirality] using hq
theorem herm (κ:ℝ) (n:E→ℕ):(RSvolume κ n).IsHermitian:=by
  have hp:0≤RSvolume κ n:=cfc_nonneg (fun _ _=>Real.sqrt_nonneg _)
  simpa using hp.isHermitian
theorem inverse_volume (a κ:ℝ) (n:E→ℕ) (w:SpinBasis n→ℂ) (r:ℝ)
    (hg:gauss (geomLegs n) w) (hq:g012 n*ᵥw=(r:ℂ) •w):
    inverse a (RSvolume κ n) (herm κ n)*ᵥw=
      (invCoeff a (Real.sqrt (κ^3*(4*|r|)/8)):ℂ) •w:=
  eigen a _ _ w (RS_four_eigen κ n w r hg hq)
theorem inverse_regulated (a κ:ℝ) (n:E→ℕ) (w:SpinBasis n→ℂ) (r:ℝ)
    (hg:gauss (geomLegs n) w) (hq:g012 n*ᵥw=(r:ℂ) •w):
    Tendsto (fun t=>regulated a t (RSvolume κ n) (herm κ n)*ᵥw) (𝓝[>] 0)
      (𝓝 ((invCoeff a (Real.sqrt (κ^3*(4*|r|)/8)):ℂ) •w)):=by
  rw [←inverse_volume a κ n w r hg hq]
  exact analytic_inverse a _ _ w (Real.sqrt_nonneg _) (RS_four_eigen κ n w r hg hq)
#print axioms inverse_volume
#print axioms inverse_regulated
#print axioms four_triples
end
end LQG.Canonical.VarTetra.Realized
