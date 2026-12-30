import LQG.SpinFoam.MelonProjectiveNull
import LQG.SpinFoam.MelonReducedControl

/-! At saturation the two CP1 variables determine a genuine
eigenline of the relative closed face SL(2,C) transport. The complex
eigenvalue is the ratio of endpoint proportionality factors, not an
independent curvature variable. Both endpoint shifts are nonzero
because all physical spinors are nonzero. The statement is purely
geometric and does not suppose that the other faces are critical. -/
namespace LQG.SpinFoam.Melon
open Complex
open scoped ComplexConjugate
noncomputable section

lemma reverse_overlap (u v : Spinor) : herm (reverseRay u) (reverseRay v)=conj (herm u v) := by
  unfold reverseRay herm
  simp only [map_add,map_mul,conj_conj,map_neg,neg_mul_neg]
  ring

lemma strict_second (γ : ℝ) (x : XY) (e : Internal)
    (h : areaDet (endpoint x.2 e true) (endpoint x.1 e true)≠0) :
    ‖returnPhase γ x e‖<1 := by
  have dst := strict_normalized_overlap _ _
    (transport_ne_zero _ (chart_ne _)) (transport_ne_zero _ (chart_ne _)) h
  have D : ‖physicalOverlap x e true‖<1 := by
    simpa only [physicalOverlap,nodeRay,if_true,reverse_overlap,norm_conj] using dst
  have src := Magnetic.overlap_le_one (node_unit x.2 e false) (node_unit x.1 e false)
  simp only [returnPhase,relativeBoost,norm_mul,norm_conj,boost_unit,one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) src).trans_lt D

lemma det_swap_zero {u v:Spinor} (h : areaDet u v=0) : areaDet v u=0 := by
  have E : areaDet v u= -areaDet u v := by unfold areaDet;ring
  rw [E,h,neg_zero]

structure EndpointMatch (x : XY) (e : Internal) where
  λ : ℂ
  μ : ℂ
  λ_ne : λ≠0
  μ_ne : μ≠0
  front_match : endpoint x.2 e false=scale λ (endpoint x.1 e false)
  back_match : endpoint x.2 e true=scale μ (endpoint x.1 e true)

lemma endpoint_not_zero (x : Point) (e : Face) (s : Bool) :
    endpoint x e s≠(0,0) := transport_ne_zero _ (chart_ne _)

theorem saturated_endpoint_match (γ : ℝ) (x : XY) (e : Internal)
    (h : ‖returnPhase γ x e‖=1) : Nonempty (EndpointMatch x e) := by
  have h0 : areaDet (endpoint x.2 e false) (endpoint x.1 e false)=0 := by
    by_contra hn
    exact (strict_first γ x e hn).ne h
  have h1 : areaDet (endpoint x.2 e true) (endpoint x.1 e true)=0 := by
    by_contra hn
    exact (strict_second γ x e hn).ne h
  obtain ⟨λ,L⟩ := (det_zero_iff _ _ (endpoint_not_zero x.1 e false)).mp (det_swap_zero h0)
  obtain ⟨μ,M⟩ := (det_zero_iff _ _ (endpoint_not_zero x.1 e true)).mp (det_swap_zero h1)
  have λn : λ≠0 := fun hλ=>by
    rw [hλ] at L
    exact endpoint_not_zero x.2 e false (by simpa [scale] using L)
  have μn : μ≠0 := fun hμ=>by
    rw [hμ] at M
    exact endpoint_not_zero x.2 e true (by simpa [scale] using M)
  exact ⟨⟨λ,μ,λn,μn,L,M⟩⟩

lemma scale_comp (a b : ℂ) (z : Spinor) : scale a (scale b z)=scale (a*b) z := by
  apply Prod.ext <;> simp [scale,mul_assoc]

lemma scale_id (z : Spinor) : scale 1 z=z := by
  apply Prod.ext <;> simp [scale]

lemma transport_id (z : Spinor) : transport 1 z=z := by
  apply Prod.ext <;> simp [transport]

lemma recover_inverse_scale (X U : Frame) (z w : Spinor) {λ : ℂ} (hλ : λ≠0)
    (h : transport U w=scale λ (transport X z)) :
    transport U⁻¹ (transport X z)=scale λ⁻¹ w := by
  have E := congrArg (transport U⁻¹) h
  rw [←transport_mul_frame,mul_inv_cancel,transport_id,transport_scale] at E
  rw [E,scale_comp,inv_mul_cancel₀ hλ,scale_id]

lemma loop_eigen (X Y U V : Frame) (z w : Spinor) (λ μ : ℂ) (hλ : λ≠0)
    (L : transport U w=scale λ (transport X z))
    (M : transport V w=scale μ (transport Y z)) :
    transport (X*U⁻¹*V*Y⁻¹) z=scale (μ/λ) z := by
  rw [transport_mul_frame,transport_mul_frame,transport_mul_frame,
    recover_inverse_scale X U z w hλ L,transport_scale,transport_scale,M,
    transport_scale,←transport_mul_frame,mul_inv_cancel,transport_id,scale_comp]
  congr 1
  ring

def relativeFaceHolonomy (x : XY) (e : Internal) : Frame :=
  fixLast x.1.1 e.1.1.1 * (fixLast x.2.1 e.1.1.1)⁻¹ *
    fixLast x.2.1 e.1.1.2 * (fixLast x.1.1 e.1.1.2)⁻¹

def loopEigenvalue {x : XY} {e : Internal} (W : EndpointMatch x e) : ℂ := W.μ/W.λ

theorem physical_loop_eigen {x : XY} {e : Internal} (W : EndpointMatch x e) :
    transport (relativeFaceHolonomy x e) (chart (x.1.2 e)) =
      scale (loopEigenvalue W) (chart (x.1.2 e)) := by
  unfold relativeFaceHolonomy loopEigenvalue
  exact loop_eigen _ _ _ _ _ _ _ _ W.λ_ne W.front_match W.back_match

#print axioms saturated_endpoint_match
#print axioms physical_loop_eigen
end
end LQG.SpinFoam.Melon
