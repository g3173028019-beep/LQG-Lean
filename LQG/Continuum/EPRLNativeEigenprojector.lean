import LQG.Continuum.EPRLNativeGramDefect
import LQG.Continuum.EPRLNativeGramCoefficient

/-! Actual noncollapsed Gram eigenprojector used in the original local
critical chart. The reference eigenray is retained; no new saddle
branch or fitted diagonal frame is introduced. -/
namespace LQG.Continuum.EPRLNativeEigenprojector
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeGramDefect
open Complex Matrix
open scoped ComplexConjugate Matrix
set_option maxHeartbeats 300000

/-- Use the actual distinct second eigenvalue of the determinant-one
relative Gram. A fixed nonzero normalization retains the reference
vector itself, not merely its projective class. -/
def eigenLift (H : Mat2) (q q0 : ℝ) (v0 : Spinor) : Spinor :=
  scale (((q0:ℂ)-(q0:ℂ)⁻¹)⁻¹) (act (H-(q:ℂ)⁻¹ • (1:Mat2)) v0)

lemma act_scalar_identity (c : ℂ) (v : Spinor) : act (c • (1:Mat2)) v=scale c v := by
  apply Prod.ext <;> simp [act,scale,Matrix.smul_apply]

/-- Exact determinant-one two-dimensional eigenprojector identity
with the measured characteristic relation trace=q+q^-1. -/
theorem actual_gram_projector_product (H : Mat2) (hd:H.det=1)
    (q:ℝ) (hq:0<q) (ht:H.trace=(q:ℂ)+(q:ℂ)⁻¹) :
    (H-(q:ℂ) • (1:Mat2))*(H-(q:ℂ)⁻¹ • (1:Mat2))=0 := by
  have hqc:(q:ℂ)≠0 := by exact_mod_cast hq.ne'
  let M : Mat2 := H-(q:ℂ)⁻¹ • (1:Mat2)
  have hAdj : H-(q:ℂ) • (1:Mat2)= -M.adjugate := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M,adjugate_fin_two,Matrix.trace_fin_two,Matrix.smul_apply] at ht ⊢ <;>
      linear_combination ht
  have hDet : M.det=0 := by
    unfold M
    rw [Matrix.det_fin_two] at hd ⊢
    simp [Matrix.smul_apply,Matrix.trace_fin_two] at ht ⊢
    field_simp [hqc] at ht ⊢
    linear_combination (q:ℂ)^2*hd-ht
  change (H-(q:ℂ) • (1:Mat2))*M=_
  rw [hAdj,Matrix.neg_mul,Matrix.adjugate_mul,hDet,zero_smul,neg_zero]

theorem actual_eigenLift_eigen (H : Mat2) (hd:H.det=1)
    (q q0:ℝ) (hq:0<q) (ht:H.trace=(q:ℂ)+(q:ℂ)⁻¹) (v0:Spinor) :
    act H (eigenLift H q q0 v0)=scale (q:ℂ) (eigenLift H q q0 v0) := by
  let M : Mat2 := H-(q:ℂ)⁻¹ • (1:Mat2)
  have hp := actual_gram_projector_product H hd q hq ht
  have hz : act (H-(q:ℂ) • (1:Mat2)) (act M v0)=(0:Spinor) := by
    rw [←act_matrix_mul,show (H-(q:ℂ) • (1:Mat2))*M=0 from hp]
    simp [act]
  rw [act_matrix_sub,act_scalar_identity] at hz
  have he := sub_eq_zero.mp hz
  unfold eigenLift
  rw [act_scale]
  change scale _ (act H (act M v0))=scale _ (scale _ (act M v0))
  rw [he]
  apply Prod.ext <;> simp [scale] <;> ring

/-- The actual reference positive eigenvalue is not the degenerate
unit eigenvalue; its genuine reference eigenvector is exactly
recovered at the center of the smooth chart. -/
theorem actual_eigenLift_base (H : Mat2) (q0 : ℝ) (hq:0<q0) (hq1:q0≠1)
    (v0:Spinor) (he:act H v0=scale (q0:ℂ) v0) :
    eigenLift H q0 q0 v0=v0 := by
  have hr:(q0-q0⁻¹)≠0 := by
    intro h
    have heq := sub_eq_zero.mp h
    have hsq : q0*q0=1 := by
      calc
        q0*q0=q0*q0⁻¹ := congrArg (fun x=>q0*x) heq
        _=1 := mul_inv_cancel₀ hq.ne'
    have h1 : q0=1 := by nlinarith
    exact hq1 h1
  have hc : ((q0:ℂ)-(q0:ℂ)⁻¹)≠0 := by
    rw [←Complex.ofReal_inv,←Complex.ofReal_sub]
    exact_mod_cast hr
  unfold eigenLift
  rw [act_matrix_sub,act_scalar_identity,he]
  have hs : scale (q0:ℂ) v0-scale (q0:ℂ)⁻¹ v0=scale ((q0:ℂ)-(q0:ℂ)⁻¹) v0 := by
    apply Prod.ext <;> simp [scale] <;> ring
  rw [hs]
  apply Prod.ext <;> simp [scale,←mul_assoc,hc]

#print axioms actual_gram_projector_product
#print axioms actual_eigenLift_eigen
#print axioms actual_eigenLift_base
end
end LQG.Continuum.EPRLNativeEigenprojector
