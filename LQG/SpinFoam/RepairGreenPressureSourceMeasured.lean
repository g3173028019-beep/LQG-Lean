import LQG.SpinFoam.RepairGreenPressureComplementary
namespace LQG.SpinFoam.Edge
open Matrix Finset Complex LightlikePort Magnetic MeasureTheory Filter
open scoped Matrix ComplexConjugate InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 200000

/-- Measurability of the original tested source, on the genuine
noncompact frame, follows from the full actual principal-series
coefficient measurability already proved for the screened Green
integral. It is not an additional unresolved source-row hypothesis. -/
theorem actual_sourceScalar_measurable {I:Type*}[Fintype I](a c d:ℕ)(γ:ℝ)(B:Frame)
    (bin:Finset ℕ)(f:L2C)(F G:∀b:ℕ,SrcTag a b c d→Fin (b+1)→I→L2C):
    Measurable (fun X:Frame=>sourceScalarAt a c d γ X B bin f F G):=by
  unfold sourceScalarAt
  apply Finset.measurable_sum
  intro b _
  apply Finset.measurable_sum
  intro z _
  apply Finset.measurable_sum
  intro y _
  apply Measurable.mul
  · apply Complex.continuous_conj.measurable.comp
    unfold sourceProbeArray radialTensorTest
    simp only [Matrix.of_apply]
    exact Finset.measurable_sum _ fun i _=> (screen_coefficient_meas c γ _ (F b z.2 y i)).mul
      (screen_coefficient_meas d γ _ (G b z.2 y i))
  · unfold physicalSourceTagArray sourceRowTest magneticInput actualPrincipalCompression
    simp only [Matrix.mul_apply,Matrix.of_apply]
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.mul ((screen_coefficient_meas a γ i.1 f).mul
      (Complex.continuous_conj.measurable.comp (screen_coefficient_meas b γ i.2 (translatedMagnetic b γ B y))))

theorem actual_green_source_price_complementary_measured {I : Type*} [Fintype I] (a c d : ℕ) (γ : ℝ)
    (B : Frame) (bin : Finset ℕ) (f : L2C)
    (F G : ∀ b : ℕ, SrcTag a b c d → Fin (b+1) → I → L2C)
    (hG : ∀ b t y, Orthonormal ℂ (G b t y)) (μ : Measure Frame) (ρ : Frame → ℝ)
    (hμ:μ≤screenHaar)
    (hρ : ∀ᵐ X ∂μ, 0 < ρ X ∧ ∃ U V : SU2compact, X⁻¹*B=embed U*cartanFrame (2*ρ X)*embed V)
    (σ Ca Cc:ℝ)(hσ:0<σ)(hσ1:σ<1)
    (ha:PriorComplementaryFrame a γ σ Ca)(hc:PriorComplementaryFrame c γ σ Cc):
    Integrable (fun X => sourceScalarAt a c d γ X B bin f F G) μ ∧
    (∫ X, ‖sourceScalarAt a c d γ X B bin f F G‖ ∂μ) ≤
      Real.sqrt (2*(1+Real.log ((a+c+d+1:ℕ):ℝ))) *
      (Real.sqrt (directFramePrice a (ordinaryPrice a Ca) * ‖f‖^2) *
       Real.sqrt (directFramePrice c (ordinaryPrice c Cc) *
         ∑ b ∈ actualSourceColors a c d bin, ∑ t : SrcTag a b c d,
           ∑ y : Fin (b+1), ∑ i : I, ‖F b t y i‖^2)) :=
  actual_green_source_price_from_complementary a c d γ B bin f F G hG μ ρ hμ hρ
    (actual_sourceScalar_measurable a c d γ B bin f F G).aestronglyMeasurable σ Ca Cc hσ hσ1 ha hc

#print axioms actual_green_source_price_complementary_measured

#print axioms actual_sourceScalar_measurable
end
end LQG.SpinFoam.Edge
