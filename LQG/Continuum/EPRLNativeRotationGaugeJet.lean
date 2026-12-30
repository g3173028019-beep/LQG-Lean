
import LQG.Continuum.EPRLNativeFiveGramChart
import LQG.SpinFoam.RotationCoherence
import LQG.Continuum.EPRLNativeMixedGroup

namespace LQG.Continuum.EPRLNativeFiveGramChart
noncomputable section
open Matrix Filter Complex LQG.SpinFoam
open scoped Matrix BigOperators Topology
set_option maxHeartbeats 600000

def standardAxis (k:Fin 3):V3:=fun j=>if j=k then 1 else 0
def bloch (z:Spinor):V3:=fun j=>boundaryAxis j z

theorem native_rotation_bloch (k j:Fin 3) (t:ℝ) (z:Spinor):
    boundaryAxis j (transport (LightlikePort.rotCurve k t) z)=
      boundaryAxis k z*standardAxis k j+
      Real.cos t*(boundaryAxis j z-boundaryAxis k z*standardAxis k j)+
      Real.sin t*(standardAxis k ⨯₃ bloch z) j := by
  rw [rotation_transport_inverse,native_rotation_action]
  have hc:Real.cos t=Real.cos (t/2)^2-Real.sin (t/2)^2:=by
    simpa [show 2*(t/2)=t by ring] using Real.cos_two_mul' (t/2)
  have hs:Real.sin t=2*Real.cos (t/2)*Real.sin (t/2):=by
    rw [mul_right_comm]
    simpa [show 2*(t/2)=t by ring] using Real.sin_two_mul (t/2)
  rw [hc,hs]
  have hn:Real.cos (t/2)^2+Real.sin (t/2)^2=1:=by
    nlinarith [Real.sin_sq_add_cos_sq (t/2)]
  ring_nf at hn
  fin_cases k <;> fin_cases j <;>
    simp [boundaryAxis,axisSpin,act,LightlikePort.pauli,herm,scale,standardAxis,bloch,
      cross_apply,Complex.mul_re,Complex.mul_im,Real.cos_neg,Real.sin_neg,neg_div,
      ←Complex.ofReal_div,Complex.cos_ofReal_re,Complex.cos_ofReal_im,Complex.sin_ofReal_re,Complex.sin_ofReal_im] <;>
    try ring
  all_goals first | (linear_combination (2*z.1.re*z.2.re+2*z.1.im*z.2.im)*hn) | (linear_combination (2*z.1.re*z.2.im-2*z.1.im*z.2.re)*hn) | (linear_combination (z.1.re^2+z.1.im^2-z.2.re^2-z.2.im^2)*hn)

theorem native_rotation_bloch_jet (k:Fin 3) (a:ℝ) (z:ℝ→Spinor) (dz:V3)
    (h:∀ j,HasDerivAt (fun t=>boundaryAxis j (z t)) (dz j) 0) (j:Fin 3):
    HasDerivAt (fun t=>boundaryAxis j (transport (LightlikePort.rotCurve k (a*t)) (z t)))
      (dz j+a*(standardAxis k ⨯₃ bloch (z 0)) j) 0 := by
  have hC:HasDerivAt (fun t=>Real.cos (a*t)) 0 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul a).cos
  have hS:HasDerivAt (fun t=>Real.sin (a*t)) a 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul a).sin
  have hCross:HasDerivAt (fun t=>(standardAxis k ⨯₃ bloch (z t)) j)
      ((standardAxis k ⨯₃ dz) j) 0:=by
    fin_cases j
    · simpa [cross_apply,bloch] using (((h 2).const_mul (standardAxis k 1)).fun_sub ((h 1).const_mul (standardAxis k 2)))
    · simpa [cross_apply,bloch] using (((h 0).const_mul (standardAxis k 2)).fun_sub ((h 2).const_mul (standardAxis k 0)))
    · simpa [cross_apply,bloch] using (((h 1).const_mul (standardAxis k 0)).fun_sub ((h 0).const_mul (standardAxis k 1)))
  have H:=(((h k).mul_const (standardAxis k j)).add
    (hC.mul ((h j).sub ((h k).mul_const (standardAxis k j))))).add (hS.mul hCross)
  convert H using 1
  · funext t
    exact native_rotation_bloch k j (a*t) (z t)
  · simp <;> ring

def rotationGaugePath (w:V3) (t:ℝ):Frame :=
  LightlikePort.rotCurve 0 (w 0*t)*LightlikePort.rotCurve 1 (w 1*t)*LightlikePort.rotCurve 2 (w 2*t)

theorem rotationGaugePath_zero (w:V3):rotationGaugePath w 0=1 := by
  simp [rotationGaugePath,(LightlikePort.isCurveThrough_rotCurve 0).1,
    (LightlikePort.isCurveThrough_rotCurve 1).1,(LightlikePort.isCurveThrough_rotCurve 2).1]

/-- Actual common SU(2) rest-frame rotation, on the original
boundary coherent spinor. The full differential is the physical
cross product, not a postulated SO(3) action. -/
theorem native_rotation_gauge_jet (w:V3) (z:ℝ→Spinor) (dz:V3)
    (h:∀ j,HasDerivAt (fun t=>boundaryAxis j (z t)) (dz j) 0) (j:Fin 3):
    HasDerivAt (fun t=>boundaryAxis j (transport (rotationGaugePath w t) (z t)))
      (dz j+(w ⨯₃ bloch (z 0)) j) 0 := by
  let z0:ℝ→Spinor:=fun t=>transport (LightlikePort.rotCurve 0 (w 0*t)) (z t)
  let z1:ℝ→Spinor:=fun t=>transport (LightlikePort.rotCurve 1 (w 1*t)) (z0 t)
  let z2:ℝ→Spinor:=fun t=>transport (LightlikePort.rotCurve 2 (w 2*t)) (z1 t)
  have hId (u:Spinor):transport (1:Frame) u=u:=by apply Prod.ext <;> simp [transport]
  have hz0:z0 0=z 0:=by simp [z0,(LightlikePort.isCurveThrough_rotCurve 0).1,hId]
  have hz1:z1 0=z 0:=by simp [z1,(LightlikePort.isCurveThrough_rotCurve 1).1,hId,hz0]
  let d0:V3:=fun j=>dz j+w 0*(standardAxis 0 ⨯₃ bloch (z 0)) j
  let d1:V3:=fun j=>d0 j+w 1*(standardAxis 1 ⨯₃ bloch (z 0)) j
  have h0(j:Fin 3):HasDerivAt (fun t=>boundaryAxis j (z0 t)) (d0 j) 0:=
    native_rotation_bloch_jet 0 (w 0) z dz h j
  have h1(j:Fin 3):HasDerivAt (fun t=>boundaryAxis j (z1 t)) (d1 j) 0:=by
    simpa [d1,hz0] using native_rotation_bloch_jet 1 (w 1) z0 d0 h0 j
  have h2:=native_rotation_bloch_jet 2 (w 2) z1 d1 h1 j
  rw [hz1] at h2
  have he:(fun t=>boundaryAxis j (transport (rotationGaugePath w t) (z t)))=
      (fun t=>boundaryAxis j (z2 t)):=by
    funext t; simp [rotationGaugePath,z2,z1,z0,transport_mul_frame]
  rw [he]
  apply h2.congr_deriv
  fin_cases j <;> simp [d0,d1,standardAxis,cross_apply] <;> ring

#print axioms native_rotation_bloch
#print axioms native_rotation_gauge_jet
end
end LQG.Continuum.EPRLNativeFiveGramChart
