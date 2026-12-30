import LQG.SpinFoam.RepairCompactBoostDegree
namespace LQG.SpinFoam.CompactBoostDerivative
open Complex Matrix Finset
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam.Edge
open scoped Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 170000
theorem actual_compact_boost_hasDerivAt(l:ℕ)(p:ℝ)(g:SU2)(i j:I l):
    HasDerivAt (compactBoostColumn l p g i j) (compactBoostDerivative l p i j g) 0:=by
  have he:HasDerivAt (fun x:ℝ=>(x:ℂ)^(complexExponent l p)) (complexExponent l p) 1:=by
    by_cases h:complexExponent l p=0
    · simpa [h] using hasDerivAt_const (1:ℝ) (1:ℂ)
    · simpa using hasDerivAt_ofReal_cpow_const (x:=1) one_ne_zero h
  have h1:HasDerivAt (fun t:ℝ=>(compactMass g t:ℂ)^(complexExponent l p))
      (complexExponent l p*((normSq (g.val 0 0)-normSq (g.val 1 0):ℝ):ℂ)) 0:=by
    have heq:HasDerivAt (fun x:ℝ=>(x:ℂ)^(complexExponent l p)) (complexExponent l p) (compactMass g 0):=by
      rw [compactMass_zero]
      exact he
    simpa only [Complex.real_smul,mul_comm,Function.comp_def] using heq.scomp 0 (compactMass_deriv g)
  have h2:=raw_boost_hasDerivAt l g i j
  have hraw:rawBoost g 0=g.val:=by ext u v;simp [rawBoost]
  have h3:=h1.mul h2
  convert h3 using 1
  · rfl
  · unfold compactBoostDerivative
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul,
    compact_mass_derivative_value,compactMass_zero,ofReal_one,Complex.one_cpow,rawBoostDerivative,
      hraw,one_mul,ContinuousMap.sum_apply,coefficientC,ContinuousMap.coe_mk]
    rw [←mul_assoc]
    rfl

#print axioms actual_compact_boost_hasDerivAt
end
end LQG.SpinFoam.CompactBoostDerivative
