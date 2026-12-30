import LQG.Geometry.CoherentPhysicalVolumeLimit
import LQG.Geometry.BianchiLength

namespace LQG.Geometry.CoherentScaledBianchiVolume
noncomputable section
open Matrix Complex Filter
open scoped Topology MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ALGauss
open LQG.Geometry.CoherentAreaScale (normalized)
open LQG.Geometry.CoherentHaarNorm (pairedSpins)
open LQG.Geometry.CoherentGraspMeanSquare (classical classical_pos)
open LQG.Geometry.CoherentPhysicalVolumeLimit (physicalScale RSfactor RSError RS_classical_limit)
open LQG.Geometry.CoherentSqrtGeometryLimit (real_smul_energy)
open LQG.Geometry.CFCGeometryEnergy (energy)
open LQG.Geometry.BianchiLength (volume volume_nonneg volume_commutes)

def scaledVolume (κ:ℝ) (n:ℕ) : Mat (SpinBasis (pairedSpins n n)) := physicalScale n •volume κ (pairedSpins n n)
def classicalVolume (κ:ℝ) : ℝ := (1/Real.sqrt 6)*(RSfactor κ*Real.sqrt classical)

theorem classical_pos_volume (κ:ℝ) (hκ:0<κ) : 0<classicalVolume κ := by
  unfold classicalVolume RSfactor
  exact mul_pos (by positivity) (mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 classical_pos))

theorem scaled_nonneg (κ:ℝ) (n:ℕ) : 0 ≤ scaledVolume κ n := by
  unfold scaledVolume
  exact ((volume_nonneg κ _).posSemidef.smul (by unfold physicalScale;positivity)).nonneg

theorem scaled_herm (κ:ℝ) (n:ℕ) : (scaledVolume κ n).IsHermitian := (scaled_nonneg κ n).posSemidef.isHermitian

theorem scaled_commutes (κ:ℝ) (n:ℕ) (a:LQG.Geometry.PauliGrasp.Axis) :
    Commute (scaledVolume κ n) (∑i,geomLegs (pairedSpins n n) i a) := by
  unfold scaledVolume Commute SemiconjBy
  rw [smul_mul_assoc,mul_smul_comm,(volume_commutes κ _ a).eq]

def volumeCentered (κ:ℝ) (n:ℕ) : SpinBasis (pairedSpins n n)→ℂ := scaledVolume κ n*ᵥnormalized n-(classicalVolume κ:ℂ) •normalized n

theorem volume_error_eq (κ:ℝ) (n:ℕ) : volumeCentered κ n=(1/Real.sqrt 6:ℝ) •RSError κ n := by
  unfold volumeCentered scaledVolume volume RSError classicalVolume
  rw [smul_mulVec,smul_mulVec]
  change physicalScale n • ((1/Real.sqrt 6:ℝ) • (LQG.Geometry.FourVolumeRegularizations.RSvolume κ (pairedSpins n n)*ᵥnormalized n)) -((1/Real.sqrt 6)*(RSfactor κ*Real.sqrt classical):ℝ) •normalized n = (1/Real.sqrt 6:ℝ) • (physicalScale n • (LQG.Geometry.FourVolumeRegularizations.RSvolume κ (pairedSpins n n)*ᵥnormalized n)-(RSfactor κ*Real.sqrt classical) •normalized n)
  rw [smul_sub,smul_smul,smul_smul,smul_smul,mul_comm (physicalScale n) (1/Real.sqrt 6)]

theorem volume_centered_limit (κ:ℝ) (hκ:0≤κ) : Tendsto (fun n:ℕ=>energy (volumeCentered κ (n+2))) atTop (𝓝 0) := by
  simp_rw [volume_error_eq,real_smul_energy]
  simpa only [mul_zero] using (RS_classical_limit κ hκ).const_mul ((1/Real.sqrt 6:ℝ)^2)

#print axioms scaled_commutes
#print axioms volume_centered_limit
end
end LQG.Geometry.CoherentScaledBianchiVolume
