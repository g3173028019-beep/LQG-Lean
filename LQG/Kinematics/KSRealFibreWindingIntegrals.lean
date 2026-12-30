import LQG.Kinematics.KSRankOneFibreAutomorphism
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
/-! Pinned real bridge. The circle angle NEED NOT be globally real
on a fibre. Any path lift with endpoint jump 2πm gives the exact
electric phase and normalized SU(2) degree integral. -/
noncomputable section
namespace LQG.Kinematics.KS.OneRank.Winding.Real
open Real MeasureTheory intervalIntegral
def areaPrimitive (u:ℝ):ℝ:=(u-sin u*cos u)/2
theorem areaPrimitive_deriv (u:ℝ):HasDerivAt areaPrimitive (sin u^2) u:=by
 convert (((hasDerivAt_id u).sub ((Real.hasDerivAt_sin u).mul (Real.hasDerivAt_cos u))).div_const 2) using 1
 · rfl
 · nlinarith [Real.sin_sq_add_cos_sq u]
theorem periods (φ dφ:ℝ→ℝ)(h:∀x,HasDerivAt φ (dφ x) x)(cont:Continuous dφ)
 (m:ℤ)(jump:φ (2*π)=φ 0+(m:ℝ)*(2*π)):
 (∫x in 0..2*π, dφ x)=2*π*m ∧
 (∫x in 0..2*π, sin(φ x)^2*dφ x)=π*m:=by
 have cp:Continuous φ:=continuous_iff_continuousAt.mpr (fun x=>(h x).continuousAt)
 constructor
 · rw [integral_eq_sub_of_hasDerivAt (fun x _=>h x) cont.intervalIntegrable,jump];ring
 · have calcDer:∀x,HasDerivAt (fun y=>areaPrimitive (φ y)) (sin(φ x)^2*dφ x) x:=
     fun x=>(areaPrimitive_deriv (φ x)).comp x (h x)
   rw [integral_eq_sub_of_hasDerivAt (fun x _=>calcDer x) (((Real.continuous_sin.comp cp).pow 2).mul cont).intervalIntegrable,
       jump]
   simp only [areaPrimitive,sin_add_int_mul_two_pi,cos_add_int_mul_two_pi];ring
theorem normalized_degree (m d:ℤ):
 ((π*m)*(4*π*d))/(2*π^2)=2*m*d:=by field_simp [Real.pi_ne_zero];ring
theorem no_winding (m d:ℤ)(nd:d≠0)(ambient:2*m*d=0):m=0:=by
 rcases mul_eq_zero.mp ambient with h|h
 · rcases mul_eq_zero.mp h with z|m
   · norm_num at z
   · exact m
 · exact False.elim (nd h)
#print axioms periods
end LQG.Kinematics.KS.OneRank.Winding.Real
