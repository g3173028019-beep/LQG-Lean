import LQG.SpinFoam.MelonFaceHolonomy
import LQG.SpinFoam.MelonDeficitAngle

/-! At an actual saturated two-vertex face, the complete phase is the
unit part of its closed transport eigenvalue multiplied by
exp(i γ log|r|). The exponent convention follows the actual doubled
spin label and the Barrett wedge, so the boost and twist do not have
independent adjustable phases. No phase cancellation is postulated. -/
namespace LQG.SpinFoam.Melon
open Complex
open scoped ComplexConjugate
noncomputable section

def unitValue (z : ℂ) : ℂ := z/(‖z‖:ℂ)

lemma unit_ray_scale (z : Spinor) (λ : ℂ) (hλ : λ≠0) :
    unitRay (scale λ z)=scale (unitValue λ) (unitRay z) := by
  unfold unitRay unitValue
  rw [sizeSq_scale,Real.sqrt_mul (normSq_nonneg _),normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),
    mul_inv_rev,ofReal_mul,scale_comp,scale_comp,←ofReal_inv]
  congr 1
  field_simp [norm_ne_zero_iff.mpr hλ]

lemma reverse_scale (λ : ℂ) (v : Spinor) :
    reverseRay (scale λ v)=scale (conj λ) (reverseRay v) := by
  apply Prod.ext <;> simp [reverseRay,scale,map_mul] <;> ring

lemma source_unit_phase {x : XY} {e : Internal} (W : EndpointMatch x e) :
    physicalOverlap x e false=conj (unitValue W.λ) := by
  simp only [physicalOverlap,nodeRay,if_false,W.front_match,unit_ray_scale _ _ W.λ_ne,
    herm_scale_left,herm_self_size,unitRay_norm (endpoint_not_zero ..),ofReal_one,mul_one]

lemma sink_unit_phase {x : XY} {e : Internal} (W : EndpointMatch x e) :
    physicalOverlap x e true=unitValue W.μ := by
  simp only [physicalOverlap,nodeRay,if_true,W.back_match,unit_ray_scale _ _ W.μ_ne,
    reverse_overlap,herm_scale_left,herm_self_size,unitRay_norm (endpoint_not_zero ..),
    ofReal_one,mul_one,conj_conj]

lemma unit_ratio (λ μ : ℂ) (hλ : λ≠0) (hμ : μ≠0) :
    conj (unitValue λ)*unitValue μ=unitValue (μ/λ) := by
  have L : (‖λ‖:ℂ)≠0:=ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hλ)
  have M : (‖μ‖:ℂ)≠0:=ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hμ)
  have self : conj λ*λ=(‖λ‖:ℂ)^2 := by
    rw [←normSq_eq_conj_mul_self,normSq_eq_norm_sq,ofReal_pow]
  have C : conj λ=(‖λ‖:ℂ)^2/λ := (eq_div_iff hλ).mpr self
  unfold unitValue
  rw [map_div,conj_ofReal,norm_div,ofReal_div,C]
  field_simp [hλ,L,M] <;> ring

lemma boost_length_ratio {x : XY} {e : Internal} (W : EndpointMatch x e) :
    Real.log (sizeSq (endpoint x.2 e true)/sizeSq (endpoint x.2 e false)) -
      Real.log (sizeSq (endpoint x.1 e true)/sizeSq (endpoint x.1 e false)) =
      2*Real.log ‖loopEigenvalue W‖ := by
  rw [W.front_match,W.back_match,sizeSq_scale,sizeSq_scale,normSq_eq_norm_sq,normSq_eq_norm_sq]
  have a := (sizeSq_pos (endpoint_not_zero x.1 e false)).ne'
  have b := (sizeSq_pos (endpoint_not_zero x.1 e true)).ne'
  have L := norm_ne_zero_iff.mpr W.λ_ne
  have M := norm_ne_zero_iff.mpr W.μ_ne
  simp only [loopEigenvalue,norm_div]
  rw [Real.log_div (mul_ne_zero (pow_ne_zero _ M) b) (mul_ne_zero (pow_ne_zero _ L) a),
    Real.log_mul (pow_ne_zero _ M) b,Real.log_mul (pow_ne_zero _ L) a,Real.log_div b a,
    Real.log_div M L,Real.log_pow,Real.log_pow]
  ring

lemma boost_eigen_phase (γ : ℝ) {x:XY} {e:Internal} (W : EndpointMatch x e) :
    relativeBoost γ x e=exp (↑(γ*Real.log ‖loopEigenvalue W‖)*I) := by
  unfold relativeBoost boost
  rw [←exp_conj,map_mul,conj_ofReal,conj_I,←exp_add]
  have H := boost_length_ratio W
  congr 1
  push_cast
  linear_combination (γ/2*I)*congrArg (fun r:ℝ=>(r:ℂ)) H

theorem reduced_face_eigen_phase (γ : ℝ) {x:XY} {e:Internal} (W : EndpointMatch x e) :
    returnPhase γ x e =
      exp (↑(γ*Real.log ‖loopEigenvalue W‖)*I)*unitValue (loopEigenvalue W) := by
  rw [returnPhase,boost_eigen_phase γ W,source_unit_phase W,sink_unit_phase W,
    unit_ratio _ _ W.λ_ne W.μ_ne]
  rfl

#print axioms boost_length_ratio
#print axioms reduced_face_eigen_phase
end
end LQG.SpinFoam.Melon
