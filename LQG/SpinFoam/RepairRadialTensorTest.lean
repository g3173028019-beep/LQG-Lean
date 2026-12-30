import LQG.SpinFoam.RepairPrincipalMagneticFrame
namespace LQG.SpinFoam.Magnetic
open Complex Finset LightlikePort
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 300000

/-- Arbitrary finite Schmidt test tensor on the two actual principal
radial carriers. The spectator family is orthonormal; any finite tensor
can be put in this form by expanding its finite spectator span. -/
def radialTensorTest {I:Type*}[Fintype I](r s:ℕ)(γ:ℝ)(X:Frame)
    (f g:I→L2C)(i:MagIx r)(j:MagIx s):ℂ :=
  ∑a:I,⟪translatedMagnetic r γ X i,f a⟫_ℂ*⟪translatedMagnetic s γ X j,g a⟫_ℂ

lemma orthonormal_linear_combination_norm {I:Type*}[Fintype I](g:I→L2C)
    (hg:Orthonormal ℂ g)(a:I→ℂ):
    ‖∑i:I,a i • g i‖^2=∑i:I,‖a i‖^2:=by
  classical
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
  simp only [inner_sum,sum_inner,inner_smul_left,inner_smul_right,orthonormal_iff_ite.mp hg,
    mul_ite,mul_one,mul_zero]
  simp

  apply sum_congr rfl
  intro i _
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]

/-- Actual two-radial frame projection test. Discarding one true
radial projection costs no artificial principal label count, even
on arbitrary finite entangled Schmidt probes. This is the
tensor-positive inequality used in the source/sink frame CS. -/
theorem actual_radial_tensor_test_energy {I:Type*}[Fintype I]
    (r s:ℕ)(γ:ℝ)(X:Frame)(f g:I→L2C)(hg:Orthonormal ℂ g):
    (∑i:MagIx r,∑j:MagIx s,‖radialTensorTest r s γ X f g i j‖^2)≤
      ∑a:I,(⟪f a,actualMagneticProjector r γ X (f a)⟫_ℂ).re:=by
  simp_rw [actualMagneticProjector_energy]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun a:I=>fun k:MagIx r=>‖⟪translatedMagnetic r γ X k,f a⟫_ℂ‖^2)]
  apply sum_le_sum
  intro i _
  let c(a:I):ℂ:=⟪translatedMagnetic r γ X i,f a⟫_ℂ
  let z:L2C:=∑a:I,c a • g a
  have he(j:MagIx s):radialTensorTest r s γ X f g i j=⟪translatedMagnetic s γ X j,z⟫_ℂ:=by
    unfold radialTensorTest z c
    simp only [inner_sum,inner_smul_right]
  simp_rw [he]
  exact ((translatedMagnetic_orthonormal s γ X).sum_inner_products_le z).trans_eq
    (orthonormal_linear_combination_norm g hg c)

#print axioms actual_radial_tensor_test_energy
end
end LQG.SpinFoam.Magnetic
