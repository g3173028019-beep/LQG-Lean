import LQG.SpinFoam.RepairActualPrincipalCompression
import LQG.SpinFoam.RepairGreenAllRanks
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Finset LightlikePort Laplace Matrix Edge
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 250000
theorem actual_minimal_projector_trace(n:ℕ)(γ:ℝ)(X Y:Frame):
    (∑i:MagIx n,(⟪translatedMagnetic n γ X i,
        actualMagneticProjector n γ Y (translatedMagnetic n γ X i)⟫_ℂ).re)=
      hsNorm (actualPrincipalCompression n γ X Y)^2:=by
  simp_rw [actualMagneticProjector_energy]
  unfold hsNorm
  rw [Real.sq_sqrt (sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _),sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  change ‖⟪translatedMagnetic n γ Y j,translatedMagnetic n γ X i⟫_ℂ‖^2=
    ‖⟪translatedMagnetic n γ X i,translatedMagnetic n γ Y j⟫_ℂ‖^2
  rw [←inner_conj_symm (𝕜:=ℂ) (translatedMagnetic n γ X i) (translatedMagnetic n γ Y j),Complex.norm_conj]

/-- Actual normalized radial Green trace, computed on the precisely
constructed original positive projection family. Cartan rotations
leave this complete trace invariant, including every magnetic mode. -/
theorem actual_green_radial_projector_trace(n:ℕ)(γ R:ℝ)(X Y:Frame)(u v:SU2compact)
    (h:X⁻¹*Y=embed u*cartanFrame R*embed v):
    Real.exp (-R)*Real.sinh R*
      (∑i:MagIx n,(⟪translatedMagnetic n γ X i,
        actualMagneticProjector n γ Y (translatedMagnetic n γ X i)⟫_ℂ).re)=greenNumerator γ n R:=by
  rw [actual_minimal_projector_trace,actual_principal_compression n γ X Y u v (R/2)
    (by rwa [show 2*(R/2)=R by ring]),rotated_carrier_HS]
  rfl

def minimalGreenTrace(n:ℕ)(γ:ℝ)(R:ℝ):ℝ :=
  Real.exp (-R)*Real.sinh R*
    (∑i:MagIx n,(⟪translatedMagnetic n γ 1 i,
      actualMagneticProjector n γ (cartanFrame R) (translatedMagnetic n γ 1 i)⟫_ℂ).re)

theorem minimalGreenTrace_eq(n:ℕ)(γ:ℝ)(R:ℝ):
    minimalGreenTrace n γ R=greenNumerator γ n R:=by
  unfold minimalGreenTrace
  apply actual_green_radial_projector_trace n γ R 1 (cartanFrame R) 1 1
  simp [embed]

/-- Actual lowest compact trace of the Green form with the normalized
radial hyperbolic measure, with the true physical full L² objects
rather than a bare matrix-entry hypothesis. The higher-K form bound
still requires the separate dense K-type and adjacent boost proof. -/
theorem actual_green_lowest_trace_bound(n:ℕ)(γ:ℝ):
    IntegrableOn (minimalGreenTrace n γ) (Set.Ioi 0) ∧
      (∫ R in Set.Ioi (0:ℝ),minimalGreenTrace n γ R)/((n:ℝ)+1)≤
        (33+16*Real.log ((n:ℝ)+1))/((n:ℝ)+1):=by
  rw [show minimalGreenTrace n γ=greenNumerator γ n from funext (minimalGreenTrace_eq n γ)]
  exact ⟨(actual_green_all_ranks γ n).1,green_minimal_bound γ n⟩

#print axioms actual_minimal_projector_trace
#print axioms actual_green_lowest_trace_bound


end
end LQG.SpinFoam.Magnetic
