import LQG.SpinFoam.MelonPhysicalTransportStrata
import LQG.SpinFoam.MelonModulusDefect

/-! Converse to the closed-face eigenline obstruction: once a true
eigenline of the closed frame transport is selected, the other
vertex's projective ray is uniquely forced by the front transported
ray. If both rays lie in the selected affine CP¹ charts, they are a
true saturated return pair. This is a face-by-face statement with
fixed frames and does not impose vertex closure/stationarity. -/
namespace LQG.SpinFoam.Melon
open Complex
open scoped ComplexConjugate
noncomputable section

def pairedRay (X U : Frame) (z : Spinor) : Spinor :=
  transport U⁻¹ (transport X z)

lemma paired_front (X U : Frame) (z : Spinor) :
    transport U (pairedRay X U z)=transport X z := by
  rw [pairedRay,←transport_mul_frame,inv_mul_cancel,transport_id]

lemma paired_back (X Y U V : Frame) (z : Spinor) :
    transport V (pairedRay X U z)=
      transport Y (transport (X*U⁻¹*V*Y⁻¹) z) := by
  rw [pairedRay,←transport_mul_frame,←transport_mul_frame,←transport_mul_frame]
  have H : X*U⁻¹*V*Y⁻¹*Y=X*U⁻¹*V := by simp only [mul_assoc,inv_mul_cancel,mul_one]
  rw [H] <;> simp only [mul_assoc]

lemma eigenline_match (X Y U V : Frame) (z : Spinor) (r : ℂ)
    (h : transport (X*U⁻¹*V*Y⁻¹) z=scale r z) (c d : ℂ) :
    areaDet (transport U (scale d (pairedRay X U z))) (transport X (scale c z))=0 ∧
      areaDet (transport V (scale d (pairedRay X U z))) (transport Y (scale c z))=0 := by
  constructor
  · rw [transport_scale,transport_scale,paired_front,areaDet_scale_pair,transport_determinant]
    unfold areaDet
    ring
  · rw [transport_scale,transport_scale,paired_back,h,transport_scale,scale_comp,areaDet_scale_pair,
      transport_determinant]
    unfold areaDet
    ring

lemma aligned_return_saturation (γ : ℝ) (x : XY) (e : Internal)
    (F : areaDet (endpoint x.2 e false) (endpoint x.1 e false)=0)
    (B : areaDet (endpoint x.2 e true) (endpoint x.1 e true)=0) :
    ‖returnPhase γ x e‖=1 := by
  have H := exact_return_loss_sq γ x e
  simp [faceDefect,normalizedDefect,F,B] at H
  have L := norm_nonneg (returnPhase γ x e)
  nlinarith [sq_nonneg (‖returnPhase γ x e‖-1)]

theorem saturated_return_iff_endpoint_alignments (γ : ℝ) (x : XY) (e : Internal) :
    ‖returnPhase γ x e‖=1 ↔
      areaDet (endpoint x.2 e false) (endpoint x.1 e false)=0 ∧
      areaDet (endpoint x.2 e true) (endpoint x.1 e true)=0 := by
  constructor
  · intro h
    obtain ⟨W⟩:=saturated_endpoint_match γ x e h
    rw [W.front_match,W.back_match]
    constructor <;> unfold areaDet scale <;> ring
  · rintro ⟨F,B⟩
    exact aligned_return_saturation γ x e F B

/-- On the actual finite affine chart, the spinor at the second vertex
is uniquely the normalized affine projective image of the first
spinor under the front frame pullback. -/
theorem saturated_affine_other_ray (γ : ℝ) (x : XY) (e : Internal)
    (h : ‖returnPhase γ x e‖=1) :
    let w:=pairedRay (fixLast x.1.1 e.1.1.1) (fixLast x.2.1 e.1.1.1) (chart (x.1.2 e))
    w.1≠0 ∧ x.2.2 e=w.2/w.1 := by
  obtain ⟨W⟩:=saturated_endpoint_match γ x e h
  let X:=fixLast x.1.1 e.1.1.1
  let U:=fixLast x.2.1 e.1.1.1
  let z:=chart (x.1.2 e)
  let w:=pairedRay X U z
  change w.1≠0 ∧ x.2.2 e=w.2/w.1
  have H := congrArg (transport U⁻¹) W.front_match
  change transport U⁻¹ (transport U (chart (x.2.2 e)))=
    transport U⁻¹ (scale W.λ (transport X z)) at H
  rw [←transport_mul_frame,mul_inv_cancel,transport_id,transport_scale] at H
  change chart (x.2.2 e)=scale W.λ w at H
  have A:=congrArg Prod.fst H
  have B:=congrArg Prod.snd H
  change (1:ℂ)=W.λ*w.1 at A
  change x.2.2 e=W.λ*w.2 at B
  have w0:w.1≠0 := by
    intro w0
    rw [w0,mul_zero] at A
    exact one_ne_zero A
  refine ⟨w0,?_⟩
  rw [B]
  apply (eq_div_iff w0).mpr
  linear_combination w.2*A.symm

theorem eigenline_saturation_on_charts (γ : ℝ) (x : XY) (e : Internal)
    (r α β : ℂ) (z : Spinor)
    (h : transport (relativeFaceHolonomy x e) z=scale r z)
    (F : chart (x.1.2 e)=scale α z)
    (G : chart (x.2.2 e)=scale β
      (pairedRay (fixLast x.1.1 e.1.1.1) (fixLast x.2.1 e.1.1.1) z)) :
    ‖returnPhase γ x e‖=1 := by
  apply (saturated_return_iff_endpoint_alignments γ x e).mpr
  simpa only [endpoint,if_false,if_true,F,G] using
    eigenline_match (fixLast x.1.1 e.1.1.1) (fixLast x.1.1 e.1.1.2)
      (fixLast x.2.1 e.1.1.1) (fixLast x.2.1 e.1.1.2) z r h α β

#print axioms saturated_return_iff_endpoint_alignments
#print axioms saturated_affine_other_ray
#print axioms eigenline_saturation_on_charts
end
end LQG.SpinFoam.Melon
