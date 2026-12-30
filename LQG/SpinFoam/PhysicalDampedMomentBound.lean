import LQG.SpinFoam.NonstationaryFaceRecurrence
import LQG.SpinFoam.PeakDampingEstimate

/-! Quantitative majorants for every remainder in the actual two-axis
recursion. They are relative to the entire integrable angular
zero-spin density rather than to the infinite Lebesgue area. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open MeasureTheory Complex Set KernelIBP
open scoped ContDiff
noncomputable section
def denP(X Y:Frame)(u:ℂ):ℝ:=rho (Aparam X Y u)
theorem denP_pos(X Y:Frame)(u:ℂ):0 < denP X Y u:=sq_pos_of_pos (inv_pos.mpr (radiusP X Y u))
theorem denP_integrable(X Y:Frame):Integrable (denP X Y):=by
  have eq:denP X Y=fun u=>(constantMass X Y)⁻¹*pairMass X Y u:=by
    funext u;have h:=restore_density X Y u
    have hz:constantMass X Y≠0:=(const_pos X Y).ne'
    have iden:GroupHessian.invFaceDensity X Y (chart u)=pairMass X Y u:=by rw [pairMass,←frame_length_form,←frame_length_form];rfl
    rw [iden] at h;rw [←h,←mul_assoc,inv_mul_cancel₀ hz,one_mul];rfl
  rw [eq];exact (frame_pair_integrable X Y).const_mul _
theorem int_weight{H:ℂ→ℂ}{ρ:ℂ→ℝ}(hi:Integrable ρ){c M:ℝ}(cp:0≤c)(bd:∀u,c*‖H u‖≤M*ρ u):
    c*‖∫u,H u‖≤ M*∫u,ρ u:=by
  have T:‖∫u,(c:ℂ)*H u‖≤∫u,M*ρ u:=norm_integral_le_of_norm_le (hi.const_mul M) (ae_of_all _ fun u=>by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg cp];apply bd)
  simpa only [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg cp] using T
theorem drawn_bound{ξ χ:Spinor}{ε:ℝ}{F:V→ℂ}(sf:ContDiff ℝ ∞ F)(wf:window F):
    ∃C:ℝ,0≤C ∧ ∀X Y:Frame,ε ≤ columnMis X Y ξ χ→∀u,‖F (Aparam X Y u)‖≤C:=by
  obtain ⟨b,h⟩:=(compact_param (up 1) ξ χ ε).exists_bound_of_continuousOn sf.continuous.continuousOn
  refine ⟨max 0 b,le_max_left ..,?_⟩
  intro X Y mis u
  by_cases sm:‖u‖≤2
  · exact (h _ (chart_eligible X Y mis sm)).trans (le_max_right ..)
  · rw [window_zero wf (chart_out X Y (lt_of_not_ge sm)),norm_zero];exact le_max_left ..
theorem bounded_moments(k n:ℕ)(p:ℝ){ξ η:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq η=1)(ε:ℝ)
    {R:V→ℝ}{F:V→ℂ}(sr:ContDiff ℝ ∞ R)(sf:ContDiff ℝ ∞ F)(wf:window F):
    ∃C:ℝ,0≤C ∧ ∀X Y:Frame,ε ≤ columnMis X Y ξ (antipode η)→∀m:ℕ,
      ‖obs (n+1) p X Y ξ η (m+1) F‖≤C*(∫u,denP X Y u) ∧
      ((m+1:ℕ):ℝ)^k*‖obs (n+1) p X Y ξ η (m+1) (dark k ξ (antipode η) R F)‖≤C*(∫u,denP X Y u):=by
  let G(x:V):ℂ:=(R x:ℂ)*F x
  obtain ⟨b,bp,hb⟩:=drawn_bound (ξ:=ξ) (χ:=antipode η) (ε:=ε) sf wf
  obtain ⟨a,ap,ha⟩:=drawn_bound (ξ:=ξ) (χ:=antipode η) (ε:=ε) (F:=G) ((smLift sr).mul sf) (prod_window _ wf)
  let E:ℝ:=2^k*k.factorial
  refine ⟨max b (E*a),bp.trans (le_max_left ..),?_⟩
  intro X Y mis m
  let ρ:=denP X Y;let f:=Kchart (n+1) p X Y ξ η
  have normF(u:ℂ):‖f u‖=‖Q ξ (antipode η) (Aparam X Y u)‖^(n+1):=face_norm _ _ _ _ (chart_ne _) _ _
  have ceiling(u:ℂ):‖Q ξ (antipode η) (Aparam X Y u)‖≤1:=Qle _ _ (chart_ne u) ux uy
  have r0(u:ℂ):0≤ρ u:=(denP_pos X Y u).le
  have bound(u:ℂ):‖f u^(m+1)*amplitude X Y F u‖ ≤ max b (E*a)*ρ u:=by
    change ‖f u^(m+1)*((ρ u:ℂ)*F (Aparam X Y u))‖≤_
    rw [norm_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg (r0 u)]
    have pow:‖f u‖^(m+1)≤1:=pow_le_one₀ (norm_nonneg _) (by rw [normF];exact pow_le_one₀ (norm_nonneg _) (ceiling u))
    calc _ ≤ ρ u*‖F (Aparam X Y u)‖:=mul_le_of_le_one_left (mul_nonneg (r0 u) (norm_nonneg _)) pow
         _ ≤ _:=by rw [mul_comm];exact mul_le_mul_of_nonneg_right ((hb X Y mis u).trans (le_max_left ..)) (r0 u)
  constructor
  · exact (one_mul _).symm.le.trans (int_weight (denP_integrable X Y) zero_le_one (fun u=>by rw [one_mul];exact bound u))
  · apply int_weight (denP_integrable X Y) (by positivity)
    intro u
    let x:=Aparam X Y u;let q:=‖Q ξ (antipode η) x‖
    have cp:0≤q:=norm_nonneg _;have c1:q≤1:=ceiling u
    have dn:0≤1-q^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr c1) (by linarith : 0≤1+q)]
    have fpower:‖f u‖^(m+1)≤q^m:=by rw [normF,←pow_mul];apply pow_le_pow_of_le_one cp c1; nlinarith
    have ex:‖dark k ξ (antipode η) R F x‖=(1-q^2)^k*‖G x‖:=by
      change ‖(↑(damp k ξ (antipode η) x*R x):ℂ)*F x‖=_;rw [ofReal_mul,mul_assoc,norm_mul,Complex.norm_real]
      change |(1-normSq (Q ξ (antipode η) x))^k| * _=_
      rw [normSq_eq_norm_sq,abs_of_nonneg (pow_nonneg dn _)]
    change ((m+1:ℕ):ℝ)^k*‖f u^(m+1)*((ρ u:ℂ)*dark k ξ (antipode η) R F x)‖≤_
    rw [norm_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg (r0 u),ex]
    calc
      _ ≤ ((m+1:ℕ):ℝ)^k*(q^m*(ρ u*((1-q^2)^k*‖G x‖))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fpower (mul_nonneg (r0 u) (mul_nonneg (pow_nonneg dn _) (norm_nonneg _)))) (by positivity)
      _ = (((m+1:ℕ):ℝ)^k*q^m*(1-q^2)^k)*‖G x‖*ρ u:=by ring
      _ ≤ (E*a)*ρ u:=mul_le_mul_of_nonneg_right (mul_le_mul (peak_damping cp c1 m k) (ha X Y mis u) (norm_nonneg _) (by positivity)) (r0 u)
      _ ≤ _:=mul_le_mul_of_nonneg_right (le_max_right ..) (r0 u)
#print axioms bounded_moments
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
