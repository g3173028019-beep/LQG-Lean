import LQG.Canonical.HLLActualCubicGrowth
import LQG.Canonical.HLLActualHaarHolonomyNorm

/-! Actual AL volume commutator bound at the rectangular magnetic
channel level. This is the precise linear-in-spin consequence of the
gapless spectral integral and the native cubic Leibniz calculation.
The remaining transfer to Haar Fourier blocks concerns the original
normalized holonomy entry, not a spectral gap or a lower volume bound. -/
namespace LQG.Canonical.HLLActualVolumeLinearGrowth
open HLLActualCubicGrowth HLLActualFluxNorm HLLGaplessVolumeCommutator
open ContinuousLinearMap Matrix
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume LQG.Geometry.PauliGrasp
open scoped Matrix InnerProductSpace
noncomputable section
variable {E : Type} [Fintype E] [LinearOrder E]

theorem actual_volume_linear (κ c : ℝ) (hc : 0≤c)
    (spectral : FiniteHermitianIntegral κ c)
    (m n : E→ℕ) (T : E→LQG.Geometry.FluxTetrahedron.V)
    (X : magnetic m→L[ℂ] magnetic n) (J d x : ℝ)
    (hJ : 0≤J) (hd : 0≤d) (hx : 0≤x) (hX : ‖X‖≤x)
    (hm : ∀ e, (m e:ℝ)+1≤J) (hn : ∀ e, (n e:ℝ)+1≤J)
    (h : ∀ e a, ‖delta X (flux n e a) (flux m e a)‖≤d) :
    ‖delta X (Matrix.toEuclideanCLM (𝕜:=ℂ) (Vop κ n T))
      (Matrix.toEuclideanCLM (𝕜:=ℂ) (Vop κ m T))‖
      ≤ (6*c*Real.sqrt (x*((triples (ι:=E)).card:ℝ)*18*d))*J := by
  have hQ := actual_Q_delta m n T X J d hJ hd hm hn h
  have hvol := actual_AL_rectangular κ c hc spectral n m T T X
  change ‖delta X (Matrix.toEuclideanCLM (𝕜:=ℂ) (Vop κ n T))
    (Matrix.toEuclideanCLM (𝕜:=ℂ) (Vop κ m T))‖
      ≤ 6*c*Real.sqrt (‖X‖*‖delta X (Q n T) (Q m T)‖) at hvol
  calc
    _≤6*c*Real.sqrt (‖X‖*‖delta X (Q n T) (Q m T)‖) := hvol
    _≤6*c*Real.sqrt (x*((triples (ι:=E)).card*(18*J^2*d))) := by
      gcongr
    _=_ := by
      rw [show x*((triples (ι:=E)).card*(18*J^2*d))=
        (x*((triples (ι:=E)).card:ℝ)*18*d)*J^2 by ring,
          Real.sqrt_mul (by positivity),Real.sqrt_sq hJ]
      ring

#print axioms actual_volume_linear
end
end LQG.Canonical.HLLActualVolumeLinearGrowth
