import LQG.Kinematics.KSRankThreeActualAutomorphism
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Tactic
/-! Pinned Mathlib bridge to the genuine real square root of the
absolute triad determinant and to change of variables for Lebesgue
integrals on arbitrary measurable coordinate pieces. These are not
approximations by a pointwise quadrature or by constant matrices. -/
noncomputable section
namespace LQG.Kinematics.KS.Cartan.RealChart
open Set MeasureTheory
open LQG.Kinematics.PetalOrientation (Q V)
open Chart
abbrev Point:=Fin 3→ℝ
def canonical (E:Frame ℝ):Frame ℝ:=coframe E (Real.sqrt |jac E|)⁻¹
def hand (E:Frame ℝ):ℝ:=if 0<jac E then 1 else -1
theorem normalization {E:Frame ℝ}(ne:jac E≠0):
 (Real.sqrt |jac E|)⁻¹*(Real.sqrt |jac E|)⁻¹*jac E=hand E:=by
 have pos:=abs_pos.mpr ne;have h:=Real.sq_sqrt pos.le
 have inv:=ne_of_gt (Real.sqrt_pos.mpr pos)
 field_simp [inv];unfold hand;split_ifs with g
 · rw [abs_of_pos g] at h;nlinarith
 · rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt g) ne)] at h;nlinarith
theorem recover {E:Frame ℝ}(ne:jac E≠0)(a:Axis):
 biv (canonical E) a=V.scale (hand E) (E a):=reconstructed _ _ _ (normalization ne) _
theorem canonical_push {J E:Frame ℝ}(orientation:0<jac J):
 canonical (densityPush J E)=transformed J (canonical E):=by
 funext a;apply coframe_push
 rw [det_density,abs_mul,abs_of_pos (mul_pos orientation orientation),Real.sqrt_mul (mul_self_nonneg _)]
 rw [Real.sqrt_mul_self orientation.le]
 simp [mul_inv_rev,mul_assoc,ne_of_gt orientation]
def axis:Axis→Fin 3 | .x=>0 | .y=>1 | .z=>2
def row (M:Point→L[ℝ]Point):Frame ℝ:=fun a=>let v:=M (Pi.single (axis a) 1);⟨v 0,v 1,v 2⟩
theorem jac_is_det (M:Point→L[ℝ]Point):jac (row M)=M.det:=by
 rw [←LinearMap.det_toMatrix' M.toLinearMap]
 simp only [Matrix.det_fin_three,LinearMap.toMatrix'_apply]
 dsimp [jac,row,axis,V.vol,V.cross,V.dot];ring
/-- F is the forward coordinate change in this formula. On a chart
overlap it is the inverse of the physical active diffeomorphism φ.
S is any measurable part where F is injective and oriented. -/
theorem integral_primitive (F:Point→Point)(S:Set Point)(meas:MeasurableSet S)
 (J:Point→Point→L[ℝ]Point)(der:∀x∈S,HasFDerivWithinAt F (J x) S x)
 (good:InjOn F S)(pos:∀x∈S,0<jac (row (J x)))
 (old now ks:Point→ℝ)
 (localLaw:∀x∈S,now x-jac (row (J x))*old (F x)=ks x)
 (hn:IntegrableOn now S)(ho:IntegrableOn old (F '' S)):
 (∫x in S,ks x)=(∫x in S,now x)-(∫x in F '' S,old x):=by
 let pulled:=fun x=>|(J x).det| • old (F x)
 have cp:IntegrableOn pulled S:=
  (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume meas der good old).mp ho
 have change:∫x in F '' S,old x=∫x in S,pulled x:=
  integral_image_eq_integral_abs_det_fderiv_smul volume meas der good old
 rw [change,←integral_sub hn cp];apply setIntegral_congr_fun meas
 intro x hx
 dsimp [pulled];rw [←jac_is_det,abs_of_pos (pos x hx),smul_eq_mul]
 exact (localLaw x hx).symm
/-- For an actual domain-preserving transformation aE=E, old=now,
and the real stabilizer charge, not just its exponential, vanishes. -/
theorem stabilizer (F:Point→Point)(S:Set Point)(meas:MeasurableSet S)
 (J:Point→Point→L[ℝ]Point)(der:∀x∈S,HasFDerivWithinAt F (J x) S x)
 (good:InjOn F S)(pos:∀x∈S,0<jac (row (J x)))(onto:F '' S=S)
 (prim ks:Point→ℝ)(integrable:IntegrableOn prim S)
 (localLaw:∀x∈S,prim x-jac (row (J x))*prim (F x)=ks x):
 (∫x in S,ks x)=0:=by
 have h:=integral_primitive F S meas J der good pos prim prim ks localLaw integrable (onto ▸ integrable)
 simpa [onto] using h
#print axioms recover
#print axioms integral_primitive
end LQG.Kinematics.KS.Cartan.RealChart
