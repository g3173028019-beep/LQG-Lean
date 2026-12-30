import LQG.SpinFoam.QuantizedSimplexSector
/-! The two stationary phase values for fully reconstructed geometric
boundary spinors, in their aligned phase convention: signed Lorentzian
Regge action with the half-integral areas and physical Immirzi factor.
No symmetry between the two Hessian coefficients is used. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Finset GroupHessian Benchmark
noncomputable section
variable {P:NormalGeometry}(R:NormalGeometry.GeometricDatum P)
lemma geometric_frequency(γ:ℝ):
    (∑e,shiftLabel γ 0 (gaugeSource R) e*logRatio (gaugeSource R) e)=γ*normalAction P:=by
  unfold normalAction;rw [mul_sum];apply sum_congr rfl;intro e he
  rw [normal_log];change (γ*((R.D.twoSpin e:ℝ)/2+0))*_=γ*_;rw [R.spin];ring
lemma aligned_physical(γ:ℝ):labelledVertex (shiftLabel γ 0 R.D) R.D=exp (↑(γ*normalAction P)*I):=by
  have face(e:Face):labelledFace (shiftLabel γ 0 R.D) R.D e=exp (↑(shiftLabel γ 0 R.D e*logRatio R.D e)*I):=by
    change exp _*angular (transport (R.D.frame e.1.1) (R.D.z e)) (transport (R.D.frame e.1.2) (R.D.z e)) (R.D.front e) (R.D.back e)^_=_
    rw [R.front,R.back,aligned_angular_one (transport_ne_zero _ (R.D.nonzero e)) (transport_ne_zero _ (R.D.nonzero e)),one_pow,mul_one];rfl
  unfold labelledVertex;simp_rw [face];rw [←exp_sum,←sum_mul,←ofReal_sum]
  have f:=geometric_frequency R γ;simp only [gaugeSource,gauge_log] at f
  exact congrArg (fun k:ℝ=>(exp ((k:ℂ)*I))) f
lemma signed_phases(γ:ℝ)(h:NodeParity P)(g:StrictGram P):
    let S:=normalSector R γ h g
    S.phase false=exp (↑(γ*normalAction P)*I) ∧ S.phase true=exp (-↑(γ*normalAction P)*I):=by
  let S:=normalSector R γ h g
  have pos:S.phase false=exp (↑(γ*normalAction P)*I):=by
    change labelledVertex (shiftLabel γ 0 R.D) (gaugeSource R)=_;rw [gaugeSource,gauge_phase];exact aligned_physical R γ
  refine ⟨pos,?_⟩
  change S.phase true=_;rw [S.phase_separation,pos]
  have f:(∑e,S.labels e*logRatio S.D e)=γ*normalAction P:=geometric_frequency R γ
  rw [f,←exp_add];congr 1;push_cast;ring
#print axioms signed_phases
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
