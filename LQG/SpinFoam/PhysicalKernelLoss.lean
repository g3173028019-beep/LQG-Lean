import LQG.SpinFoam.ResolvedPhysicalDerivative
import LQG.SpinFoam.CompactActualLoss

/-! The continuous loss on the resolved face is dominated by the actual
attenuation plus the two actual directional derivatives. Both estimates
remain uniform as the matrix condition numbers diverge and as an overlap
vanishes, with a fixed constant four. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix
noncomputable section
def faceK(n:ℕ)(p:ℝ)(X Y:Frame)(z ξ η:Spinor):ℂ:=coherentKernel n p (transport X z) (transport Y z) ξ η
def dK(n:ℕ)(p:ℝ)(X Y:Frame)(z ξ η w:Spinor):ℂ:=deriv (directionalWedge n p X Y z w ξ η) 0
def actualLoss(n:ℕ)(p:ℝ)(X Y:Frame)(z ξ η:Spinor):ℝ:=
  1-‖faceK n p X Y z ξ η‖+4*(‖dK n p X Y z ξ η (antipode z)‖+‖dK n p X Y z ξ η (scale I (antipode z))‖)
theorem face_norm(n:ℕ)(p:ℝ)(X Y:Frame){z:Spinor}(nz:z≠(0,0))(ξ η:Spinor):
    ‖faceK n p X Y z ξ η‖=‖physicalQ X Y z ξ (antipode η)‖^n:=by
  have sp:=mag_pos (transport_ne_zero X nz);have tp:=mag_pos (transport_ne_zero Y nz)
  have ax:=unitRay_norm (transport_ne_zero X nz);have ay:=unitRay_norm (transport_ne_zero Y nz)
  have angle:=angular_base ax ay sp tp ξ η
  rw [scale_mag (transport_ne_zero X nz),scale_mag (transport_ne_zero Y nz)] at angle
  change ‖phase p _ _ * angular _ _ _ _ ^ n‖=_
  rw [norm_mul,phase_unit,one_mul,angle,norm_pow];rfl
theorem Qle(X Y:Frame){z ξ η:Spinor}(nz:z≠(0,0))(ux:sizeSq ξ=1)(uy:sizeSq η=1):‖physicalQ X Y z ξ (antipode η)‖≤1:=by
  unfold physicalQ crossQ;rw [norm_mul]
  exact mul_le_one₀ (overlap_bound (unitRay_norm (transport_ne_zero X nz)) ux) (norm_nonneg _) (overlap_bound ((sizeSq_antipode η).trans uy) (unitRay_norm (transport_ne_zero Y nz)))
theorem dnorm(n:ℕ)(p:ℝ)(X Y:Frame){z:Spinor}(uz:sizeSq z=1)(ξ η w:Spinor):
    ‖physicalQ X Y z ξ (antipode η)‖^n*‖trueSymbol (n+1) p X Y z ξ (antipode η) w‖≤4*‖dK (n+1) p X Y z ξ η w‖:=by
  have nz:z≠(0,0):=by rintro rfl;simp [sizeSq] at uz
  have L:=congrArg norm (bridge nz n p X Y ξ η w)
  simp only [norm_mul,norm_pow,phase_unit,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rlen_pos X nz),abs_of_pos (rlen_pos Y nz)] at L
  rw [←L];change rlen X z*rlen Y z*‖dK _ _ _ _ _ _ _ _‖≤_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc rlen X z*rlen Y z ≤ 2*2:=mul_le_mul (rlen_le X uz) (rlen_le Y uz) (rlen_pos Y nz).le (by norm_num)
       _ = _:=by norm_num
theorem loss_bound(n:ℕ)(p:ℝ)(X Y:Frame){z ξ η:Spinor}(uz:sizeSq z=1)(ux:sizeSq ξ=1)(uy:sizeSq η=1):
    kernelLoss n p ξ (antipode η) (make X Y z)≤actualLoss (n+1) p X Y z ξ η:=by
  have nz:z≠(0,0):=by rintro rfl;simp [sizeSq] at uz
  let q:=‖physicalQ X Y z ξ (antipode η)‖
  let w:=antipode z
  have le:q≤1:=Qle X Y nz ux uy
  have nn:0≤q:=norm_nonneg _
  have lp:q^(n+1)≤q:=by rw [pow_succ];exact mul_le_of_le_one_left nn (pow_le_one₀ nn le)
  change |1-q|+q^n*(‖trueSymbol _ _ _ _ _ _ _ w‖+‖trueSymbol _ _ _ _ _ _ _ (scale I w)‖)≤_
  rw [abs_of_nonneg (sub_nonneg.mpr le),mul_add,actualLoss,face_norm _ _ _ _ nz]
  change 1-q+(q^n*‖trueSymbol _ _ _ _ _ _ _ w‖+q^n*‖trueSymbol _ _ _ _ _ _ _ (scale I w)‖)≤1-q^(n+1)+4*(_+_)
  linarith [dnorm n p X Y uz ξ η w,dnorm n p X Y uz ξ η (scale I w)]
#print axioms face_norm
#print axioms loss_bound
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
