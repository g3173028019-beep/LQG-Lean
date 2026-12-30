import LQG.SpinFoam.BenchmarkSaddles

/-! Exact values of the two first-order Lorentzian critical exponentials in
one explicit coherent boundary phase convention. These are values of the
integrand's large-spin phase, not the integrated amplitude or its Hessian. -/
namespace LQG.SpinFoam.Benchmark
open Complex Finset
open scoped BigOperators ComplexConjugate
noncomputable section

theorem overlap_unit_ray {z : Spinor} (hz : z≠(0,0)) :
    herm z (unitRay z)=(Real.sqrt (sizeSq z):ℂ) := by
  rw [unitRay,herm_scale_right,herm_self_size,←ofReal_mul]
  apply congrArg (fun x:ℝ => (x:ℂ))
  rw [←Real.sq_sqrt (sizeSq_nonneg z)] at ⊢
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp [(Real.sqrt_pos.mpr (sizeSq_pos hz)).ne']

theorem aligned_angular_one {a b : Spinor} (ha : a≠(0,0)) (hb : b≠(0,0)) :
    angular a b (unitRay a) (reverseRay (unitRay b))=1 := by
  have h2 : herm (unitRay b) b=(Real.sqrt (sizeSq b):ℂ) := by
    rw [herm_swap,overlap_unit_ray hb,conj_ofReal]
  rw [angular,reverse_of_anti,overlap_unit_ray ha,h2,←ofReal_mul,Real.sqrt_mul (sizeSq_nonneg _)]
  apply div_self
  exact_mod_cast (mul_pos (Real.sqrt_pos.mpr (sizeSq_pos ha)) (Real.sqrt_pos.mpr (sizeSq_pos hb))).ne'

theorem unitAngular (e : Face) : angular (transport (frames e.val.1) (wedge e).z)
    (transport (frames e.val.2) (wedge e).z) (data.front e) (data.back e)=1 := by
  change angular _ _ (wedge e).xi (wedge e).eta=1
  rw [(wedge e).source,(wedge e).target]
  exact aligned_angular_one (transport_ne_zero _ (wedge e).nz) (transport_ne_zero _ (wedge e).nz)

theorem plusValue (γ : ℝ) : labelledVertex (shiftLabel γ 0 data) data =
    exp (↑(γ*(20*aBoost-12*bBoost))*I) := by
  have h (e : Face) : labelledFace (shiftLabel γ 0 data) data e =
      exp (↑(shiftLabel γ 0 data e*logRatio data e)*I) := by
    change exp _*angular (transport (frames e.val.1) (wedge e).z) (transport (frames e.val.2) (wedge e).z)
      (data.front e) (data.back e)^_=_
    rw [unitAngular,one_pow,mul_one];rfl
  unfold labelledVertex
  simp_rw [h]
  rw [←exp_sum,←Finset.sum_mul,←ofReal_sum,trueFrequency]

theorem minusValue (γ : ℝ) : labelledVertex (shiftLabel γ 0 data) (parityData data)=
    exp (-↑(γ*(20*aBoost-12*bBoost))*I) := by
  rw [paired_value,plusValue,←exp_add]
  congr 1
  push_cast
  ring

#print axioms plusValue
#print axioms minusValue
end
end LQG.SpinFoam.Benchmark
