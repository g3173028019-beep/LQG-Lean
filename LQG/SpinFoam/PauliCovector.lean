import LQG.SpinFoam.GeometricHessian

/-! The arbitrary complex traceless node tangent is resolved in three
Pauli axes. Its coherent expectation and its antipode pair are then
contracted against the measured tetrahedral closure, without assuming
only a pure rotation or one boost generator. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Finset
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
def pauliCoeff(V:Mat2):Fin 3→ℂ:=![(V 0 1+V 1 0)/2,(V 0 1-V 1 0)*I/2,V 0 0]
def readBoundary(c:Fin 3→ℂ)(z:Spinor):ℂ:=∑k,c k*boundaryAxis k z

theorem expectation_pauli(V:Mat2)(tr:V.trace=0)(z:Spinor):herm z (act V z)=readBoundary (pauliCoeff V) z:=by
  have t:V 1 1= -V 0 0:=by rw [trace_fin_two] at tr;linear_combination tr
  simp only [readBoundary,←pauli_expect,Fin.sum_univ_three,pauliCoeff,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  simp [herm,act,axisSpin,LightlikePort.pauli,t,Complex.ext_iff,Complex.mul_re,Complex.mul_im];constructor <;>ring
theorem read_antipodal(c:Fin 3→ℂ)(z:Spinor):readBoundary c (antipode z)= -readBoundary c z:=by
  simp only [readBoundary,bloch_antipode,ofReal_neg,mul_neg,sum_neg_distrib]
theorem cov_both{z:Spinor}(w:Spinor){c:ℂ}(c0:c≠0):covSlope (scale c z) (scale c w)=covSlope z w:=by
  rw [covSlope,covSlope,herm_scale_left,herm_scale_right,sizeSq_scale,ofReal_mul,normSq_eq_conj_mul_self,←mul_assoc,mul_div_mul_left]
  exact mul_ne_zero (by simpa using c0) c0
theorem act_scales(V:Mat2)(z:Spinor)(c:ℂ):act V (scale c z)=scale c (act V z):=by apply Prod.ext <;>simp [act,scale]<;>ring
theorem cov_group{z u:Spinor}(norm:sizeSq u=1)(align:∃c:ℂ,u=scale c z)(V:Mat2)(tr:V.trace=0):
    covSlope z (act V z)=readBoundary (pauliCoeff V) u:=by
  obtain ⟨c,cu⟩:=align
  have cn:c≠0:=by intro h;rw [cu,h] at norm;simp [scale,sizeSq] at norm
  calc _=covSlope u (act V u):=by rw [cu,act_scales,cov_both _ cn]
       _=_:=by rw [covSlope,norm,ofReal_one,div_one,expectation_pauli V tr]
theorem cov_add(a v w:Spinor):covSlope a (v+w)=covSlope a v+covSlope a w:=by simp [covSlope,herm];ring
theorem cov_first_scaled(a w:Spinor){c:ℂ}(cn:c≠0):covSlope (scale c a) w=c⁻¹*covSlope a w:=by
  have sc:scale c (scale c⁻¹ w)=w:=by apply Prod.ext <;>simp [scale,←mul_assoc,cn]
  calc _=covSlope (scale c a) (scale c (scale c⁻¹ w)):=by rw [sc]
       _=covSlope a (scale c⁻¹ w):=cov_both _ cn
       _=_:=by rw [covSlope,covSlope,herm_scale_right];ring
theorem projective_gap_rescale(X Y:Frame)(z w:Spinor){c:ℂ}(cn:c≠0):tangentGap X Y (scale c z) w=c⁻¹*tangentGap X Y z w:=by
  simp only [tangentGap,transport_scale,cov_first_scaled _ _ cn,mul_sub]
#print axioms expectation_pauli
#print axioms cov_group
end
end LQG.SpinFoam.GroupHessian
