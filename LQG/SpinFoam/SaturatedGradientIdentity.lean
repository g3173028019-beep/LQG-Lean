import LQG.SpinFoam.AngularParityPartners
import LQG.SpinFoam.BoundaryGaugePhase

/-! Quantitative, rather than just zero-set, identification of the real
angular phase derivative at a saturated coherent face. The second column
incidence vanishes exactly; the norm squared of the first incidence is
the squared CP¹ tangent mismatch times the two transported spinor lengths.
No bound is borrowed from a Gaussian normal model. -/
namespace LQG.SpinFoam.AngularTriangle
open Complex Matrix
open scoped ComplexConjugate
noncomputable section
theorem dual_cov(X:Frame)(z w:Spinor):herm (dualSpinor X z) w=covSlope (transport X z) (transport X w):=by
  simp only [dualSpinor,herm_scale_left,ofReal_inv,map_inv₀,conj_ofReal,covSlope,herm_adjoint_transport,div_eq_mul_inv,mul_comm]
theorem dual_one(X:Frame){z:Spinor}(hz:z≠(0,0)):herm z (dualSpinor X z)=1:=by
  have h:herm (dualSpinor X z) z=1:=by rw [dual_cov,covSlope,herm_self_size,div_self];exact_mod_cast (sizeSq_pos (transport_ne_zero X hz)).ne'
  rw [herm_swap,h,map_one]
theorem determinant_dual(X Y:Frame){z:Spinor}(uz:sizeSq z=1):
    areaDet (dualSpinor X z) (dualSpinor Y z)=conj (tangentGap X Y z (antipode z)):=by
  have nz:z≠(0,0):=by rintro rfl;simp [sizeSq] at uz
  have pl(A B:Spinor):herm z A*herm (antipode z) B-herm z B*herm (antipode z) A=(sizeSq z:ℂ)*areaDet A B:=by
    simp [herm,antipode,areaDet,sizeSq,normSq_eq_conj_mul_self];ring
  have id:=pl (dualSpinor X z) (dualSpinor Y z)
  rw [dual_one X nz,dual_one Y nz,uz,ofReal_one,one_mul,one_mul,one_mul] at id
  rw [←id,herm_swap (antipode z) _,herm_swap (antipode z) _,dual_cov,dual_cov,tangentGap,map_sub]
theorem return_antipode(X:Frame)(z:Spinor):act X.val (antipode (transport X z))=antipode z:=by
  have H:X.val 0 0*X.val 1 1-X.val 0 1*X.val 1 0=1:=LightlikePort.SL2C.det_eq X
  apply Prod.ext <;>simp [antipode,act,transport]
  · linear_combination -(conj z.2)*H
  · linear_combination (conj z.1)*H
theorem rescale_act(X:Frame){z:Spinor}(nz:z≠(0,0)):act X.val (transport X z)=scale (sizeSq (transport X z):ℂ) (dualSpinor X z):=by
  have ne:(sizeSq (transport X z):ℂ)≠0:=by exact_mod_cast (sizeSq_pos (transport_ne_zero X nz)).ne'
  apply Prod.ext <;>simp [dualSpinor,scale,←mul_assoc,ne]
theorem area_scale(c d:ℂ)(A B:Spinor):areaDet (scale c A) (scale d B)=(c*d)*areaDet A B:=by unfold areaDet scale;ring
theorem paired_gradient {X Y:Frame}{z ξ η:Spinor}(uz:sizeSq z=1)(ux:sizeSq ξ=1)(uy:sizeSq η=1)(sat:lorentzRatio X Y z ξ η=1):
    normSq (areaDet (act X.val ξ) (act Y.val (antipode η)))=
      sizeSq (transport X z)*sizeSq (transport Y z)*normSq (tangentGap X Y z (antipode z)) ∧
    areaDet (act X.val (antipode ξ)) (act Y.val (antipode (antipode η)))=0:=by
  have nz:z≠(0,0):=by rintro rfl;simp [sizeSq] at uz
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩:=(saturated_iff_aligned X Y nz ux uy).mp sat
  have s:=ux;rw [hc,sizeSq_scale] at s
  have t:=(sizeSq_antipode η).trans uy;rw [hd,sizeSq_scale] at t
  constructor
  · rw [hc,hd,act_scale,act_scale,area_scale,rescale_act X nz,rescale_act Y nz,area_scale,determinant_dual X Y uz]
    simp only [map_mul,normSq_ofReal,normSq_conj]
    linear_combination (sizeSq (transport X z)*sizeSq (transport Y z)*normSq (tangentGap X Y z (antipode z)))*(normSq d*sizeSq (transport Y z)*s+t)
  · rw [hc,hd,Magnetic.antipode_scale_factor,Magnetic.antipode_scale_factor,act_scale,act_scale,return_antipode,return_antipode,area_scale];simp [areaDet,mul_comm]
#print axioms determinant_dual
#print axioms paired_gradient
end
end LQG.SpinFoam.AngularTriangle
