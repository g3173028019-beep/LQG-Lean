import LQG.SpinFoam.VertexProjectiveBlock
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The normalized integral of the real Gaussian determined by the true
projective spinor Hessian, with all group frames fixed. It has scaling
lambda^(-10) before the label-dependent face prefactors; it is not a theorem
about the asymptotics of the complete vertex. -/
namespace LQG.SpinFoam
open Complex MeasureTheory Real
open scoped BigOperators
noncomputable section

def spinorGaussian (D:Boundary) (G:Fin 4→Frame) (u:Face→ℂ) (Λ:ℝ) (v:Face→ℂ) : ℝ :=
  ∏ f, Real.exp (-(Λ*faceStiffness D G u f/2)*‖v f‖^2)

theorem gaussian_chart_normalization (D:Boundary) (G:Fin 4→Frame) (u:Face→ℂ)
    (hn:∀f,0<D.twoSpin f) {Λ:ℝ} (hΛ:0<Λ) :
    (∫v:Face→ℂ,spinorGaussian D G u Λ v)=(2*Real.pi/Λ)^10/(∏ f,faceStiffness D G u f) := by
  have hp(f:Face):0<faceStiffness D G u f:=face_stiffness_pos D G u f (hn f)
  have eq(f:Face):(∫z:ℂ, Real.exp (-(Λ*faceStiffness D G u f/2)*‖z‖^2))=
      (2*Real.pi/Λ)/faceStiffness D G u f := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=ℂ) (div_pos (mul_pos hΛ (hp f)) (by norm_num))]
    rw [Complex.finrank_real_complex];norm_num;ring
  change (∫v:Face→ℂ,∏ f,Real.exp (-(Λ*faceStiffness D G u f/2)*‖v f‖^2))=_
  rw [integral_fintype_prod_volume_eq_prod (fun f:Face=>fun z:ℂ=>Real.exp (-(Λ*faceStiffness D G u f/2)*‖z‖^2))]
  simp only [eq,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,face_count,div_pow]

#print axioms gaussian_chart_normalization
end
end LQG.SpinFoam
