import LQG.SpinFoam.PortCartanDecomp
import LQG.SpinFoam.VertexNodeGauge
import LQG.SpinFoam.ReggeFaceReduction

/-! Reduction at arbitrary four-simplex Lorentz frames to opposite midpoint
boosts, retaining independent rotated front and back spinors, both unit,
without assuming they are critical or singular axes. -/
namespace LQG.SpinFoam.Magnetic
open Matrix Complex MeasureTheory LightlikePort Edge
open scoped ComplexConjugate
noncomputable section

theorem cartan_add (a b:ℝ):cartanFrame a*cartanFrame b=cartanFrame (a+b):=by
  apply Subtype.ext
  change (cartanFrame a).val*(cartanFrame b).val=(cartanFrame (a+b)).val
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_exp,Matrix.SpecialLinearGroup.coe_mul,cartanFrame,Matrix.mul_apply,Fin.sum_univ_two,←ofReal_mul,←Real.exp_add] <;> first|ring_nf|rfl

theorem cartan_zero:cartanFrame 0=1:=by
  apply Subtype.ext;ext i j;fin_cases i <;> fin_cases j <;> simp [cartanFrame]
theorem cartan_inv (r:ℝ):(cartanFrame r)⁻¹=cartanFrame (-r):=by
  apply inv_eq_of_mul_eq_one_right;rw [cartan_add,add_neg_cancel,cartan_zero]
theorem cartan_bridge(r:ℝ):diagR r=cartanFrame r:=by apply Subtype.ext;rw [coe_diagR];rfl

theorem compact_size (h:SU2compact) (ξ:Spinor):sizeSq (act h.val ξ)=sizeSq ξ:=by
  have E (z:Spinor):transport (embed h) z=act h.valᴴ z:=by
    apply Prod.ext <;> simp [transport,act,embed,Matrix.conjTranspose_apply]
  have hh:h.valᴴ*h.val=1:=Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup h.property)
  have M (A B:Mat2)(w:Spinor):act A (act B w)=act (A*B) w:=by
    apply Prod.ext <;> simp [act,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have eq:transport (embed h) (act h.val ξ)=ξ:=by rw [E,M,hh];apply Prod.ext <;> simp [act]
  rw [←compact_preserves_transport h (act h.val ξ),eq]

theorem dual_inv (z:Spinor):antipode (reverseRay z)=z:=by simp [antipode,reverseRay]
theorem dual_size (z:Spinor):sizeSq (reverseRay z)=sizeSq z:=by rw [←sizeSq_antipode,dual_inv]

theorem absorb_endpoints (γ:ℝ)(n:ℕ)(X Y:Frame)(u v:SU2compact)(ξ η:Spinor)(z:ℂ):
    chartDensity γ n (X*embed u) (Y*embed v) ξ η z=
    chartDensity γ n X Y (act u.val ξ) (reverseRay (act v.val (antipode η))) z:=by
  have F(w:Spinor):herm (transport (embed u) w) ξ=herm w (act u.val ξ):=by
    rw [herm_swap (transport _ _) _,herm_adjoint_transport,←herm_swap];rfl
  simp only [chartDensity,eprlIntegrand,coherentKernel,angular,dual_inv,transport_mul_frame,compact_preserves_transport,F,herm_adjoint_transport]
  rfl

theorem midpoint (γ:ℝ)(n:ℕ)(X Y:Frame){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1):
    ∃ r:ℝ,∃ a b:Spinor,sizeSq a=1 ∧ sizeSq b=1 ∧ coshDist (X⁻¹*Y)=Real.cosh (2*r) ∧
      (∫z:ℂ,chartDensity γ n X Y ξ η z)=∫z:ℂ,chartDensity γ n (cartanFrame (-r)) (cartanFrame r) a b z :=by
  obtain ⟨u,v,s,h⟩:=exists_cartan (X⁻¹*Y)
  let r:=s/2
  let a:=act u⁻¹.val ξ
  let b:=reverseRay (act v.val (antipode η))
  have eqs:2*r=s:=by dsimp [r];ring
  refine ⟨r,a,b,(compact_size u⁻¹ _).trans hx,?_,?_,?_⟩
  · rw [dual_size,compact_size,sizeSq_antipode,hy]
  · rw [eqs,h,coshDist_cartan]
  have left:(embed u*cartanFrame r)*(cartanFrame (-r)*embed u⁻¹)=1:=by
    rw [←mul_assoc,mul_assoc (embed u),cartan_add,add_neg_cancel,cartan_zero];simp [embed]
  have right:(embed u*cartanFrame r)*(cartanFrame r*embed v)=X⁻¹*Y:=by
    rw [h,cartan_bridge,←eqs,←mul_assoc,mul_assoc (embed u),cartan_add,←two_mul]
  rw [coherent_face_relative _ _ _ _ _ _ hx hy,←left,←right,coherent_face_left_gauge _ _ _ _ _ _ _ hx hy]
  simp_rw [absorb_endpoints];rfl

#print axioms midpoint
end
end LQG.SpinFoam.Magnetic
