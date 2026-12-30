import LQG.SpinFoam.CriticalRapidity
import LQG.SpinFoam.PortHomogeneousCasimirs

/-! The SU(2) rotation subgroup inside each Lorentzian tetrahedral frame.
The Pauli expectation is the boundary unit normal, and J reverses it. The
actual group orbit of an aligned source overlap gives exactly cos(t/2) +
i n_axis sin(t/2), not a Taylor replacement. -/
namespace LQG.SpinFoam
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

def axisSpin (k : Fin 3) (z : Spinor) : Spinor := act (LightlikePort.pauli k) z
def boundaryAxis (k : Fin 3) (z : Spinor) : ℝ := (herm z (axisSpin k z)).re

theorem pauli_adjoint (k : Fin 3) (a b : Spinor) : herm (axisSpin k a) b=herm a (axisSpin k b) := by
  fin_cases k <;> simp [axisSpin,LightlikePort.pauli,act,herm] <;> ring

theorem pauli_expect (k : Fin 3) (z : Spinor) : herm z (axisSpin k z)=(boundaryAxis k z:ℂ) := by
  have h := (herm_swap z (axisSpin k z)).trans (congrArg (starRingEnd ℂ) (pauli_adjoint k z z))
  apply Complex.ext
  · rfl
  · have im := congrArg Complex.im h
    simp only [conj_im] at im
    simpa using (show (herm z (axisSpin k z)).im=0 by linarith)

theorem bloch_antipode (k : Fin 3) (z : Spinor) : boundaryAxis k (antipode z)= -boundaryAxis k z := by
  fin_cases k <;> simp [boundaryAxis,axisSpin,act,antipode,LightlikePort.pauli,herm,
    Complex.mul_re,Complex.mul_im] <;> ring

theorem pauli_coordinate_norm (z : Spinor) :
    (boundaryAxis 0 z)^2+(boundaryAxis 1 z)^2+(boundaryAxis 2 z)^2=(sizeSq z)^2 := by
  simp [boundaryAxis,axisSpin,act,LightlikePort.pauli,herm,sizeSq,normSq_apply,mul_re,mul_im]
  ring

theorem native_rotation_action (k : Fin 3) (t : ℝ) (z : Spinor) :
    act (LightlikePort.rotCurve k t).val z =
      scale (Real.cos (t/2)) z + scale (I*Real.sin (t/2)) (axisSpin k z) := by
  apply Prod.ext <;> simp [LightlikePort.rotCurve,LightlikePort.coe_pauliCurve,
    axisSpin,act,scale,Matrix.smul_apply] <;> ring

theorem rotation_transport_inverse (k : Fin 3) (t : ℝ) (z : Spinor) :
    transport (LightlikePort.rotCurve k t) z = act (LightlikePort.rotCurve k (-t)).val z := by
  fin_cases k <;> apply Prod.ext <;> simp [LightlikePort.rotCurve,LightlikePort.coe_pauliCurve,
    LightlikePort.pauli,transport,act,Matrix.smul_apply,neg_div,← Complex.cos_conj,← Complex.sin_conj,map_ofNat] <;> (first | left;ring | ring)

theorem rotation_unit_norm (k : Fin 3) (t : ℝ) (z : Spinor) :
    sizeSq (transport (LightlikePort.rotCurve k t) z)=sizeSq z := by
  have h0 : LightlikePort.rotCurve k 0=1 :=
    (LightlikePort.isCurveThrough_rotCurve k).1
  have h := herm_adjoint_transport (LightlikePort.rotCurve k t)
    (transport (LightlikePort.rotCurve k t) z) z
  rw [herm_self_size,rotation_transport_inverse,←act_mul_frame,← LightlikePort.rotCurve_add,
    add_neg_cancel,h0] at h
  have e : act (1:Frame).val z=z := by apply Prod.ext <;> simp [act]
  rw [e,herm_self_size] at h
  simpa only [ofReal_re,←rotation_transport_inverse] using congrArg Complex.re h

theorem spinor_unalign {a xi : Spinor} (hx : sizeSq xi=1) (H : ∃ c,xi=scale c a) :
    ∃ d, a=scale d xi := by
  obtain ⟨c,hc⟩ := H
  have hn : c ≠ 0 := by rintro rfl; simp [hc,sizeSq,scale] at hx
  refine ⟨c⁻¹,?_⟩
  rw [hc]
  apply Prod.ext <;> simp [scale,← mul_assoc,hn]

def rotationOverlap (v : ℝ) (t : ℝ) : ℂ := ↑(Real.cos (t/2)) + I*↑(Real.sin (t/2))*(v:ℂ)

theorem rotate_source_overlap {a xi : Spinor} (k : Fin 3) (t : ℝ)
    (hx : sizeSq xi=1) (H : ∃ c,xi=scale c a) :
    herm (transport (LightlikePort.rotCurve k t) a) xi =
      rotationOverlap (boundaryAxis k xi) t * herm a xi := by
  have tr := herm_adjoint_transport (LightlikePort.rotCurve k t) xi a
  have h : herm (transport (LightlikePort.rotCurve k t) a) xi =
    herm a (act (LightlikePort.rotCurve k t).val xi) := by
    rw [herm_swap (transport _ a) xi,tr,←herm_swap]
  obtain ⟨d,hd⟩ := spinor_unalign hx H
  rw [h,native_rotation_action,hd,herm_scale_left,herm_scale_left]
  have addH (x y w : Spinor) : herm x (y+w)=herm x y+herm x w := by simp [herm];ring
  rw [addH,herm_scale_right,herm_scale_right,herm_self_size,hx,pauli_expect]
  simp [rotationOverlap]
  ring

theorem rotate_target_overlap {b eta : Spinor} (k : Fin 3) (t : ℝ)
    (he : sizeSq eta=1) (H : ∃ c,antipode eta=scale c b) :
    herm (antipode eta) (transport (LightlikePort.rotCurve k t) b) =
      rotationOverlap (boundaryAxis k eta) t * herm (antipode eta) b := by
  have h := rotate_source_overlap k t ((sizeSq_antipode eta).trans he) H
  rw [herm_swap (antipode eta) _,h,bloch_antipode,map_mul,←herm_swap]
  simp [rotationOverlap,←Complex.cos_conj,←Complex.sin_conj,map_ofNat]

#print axioms pauli_coordinate_norm
#print axioms rotate_source_overlap
#print axioms rotate_target_overlap
end
end LQG.SpinFoam
