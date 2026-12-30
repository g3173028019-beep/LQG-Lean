import LQG.SpinFoam.MovingLabelTransport
/-! Uniform bounds on all iterated smooth angular weights jointly in
the compact moving principal label and arbitrarily large noncompact
frames. The modulus of the physical complex power is independent of p. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved.MovingLabel
open MeasureTheory Complex Metric Set KernelIBP
open scoped ContDiff
noncomputable section
attribute [local irreducible] paramSet Aparam columnMis in
lemma sampled_bound{K:Set ℝ}(kc:IsCompact K){ξ χ:Spinor}{ε:ℝ}{F:PV→ℂ}(s:ContDiff ℝ ∞ F)(w:∀p:ℝ,window (fun x=>F (p,x))):
    ∃C:ℝ,0≤C ∧ ∀p∈K,∀X Y:Frame,ε≤columnMis X Y ξ χ→∀u,‖F (p,Aparam X Y u)‖≤C:=by
  obtain ⟨b,h⟩:=(kc.prod (compact_param (up 1) ξ χ ε)).exists_bound_of_continuousOn s.continuous.continuousOn
  refine ⟨max 0 b,le_max_left ..,?_⟩;intro p pk X Y mis u
  by_cases sm:‖u‖≤2
  · have hc:Aparam X Y u∈paramSet (up 1) ξ χ ε:=chart_eligible X Y mis sm
    exact (h (p,Aparam X Y u) ⟨pk,hc⟩).trans (le_max_right ..)
  · rw [show F (p,Aparam X Y u)=0 from window_zero (w p) (chart_out X Y (lt_of_not_ge sm)),norm_zero];exact le_max_left ..
set_option maxHeartbeats 320000 in
lemma moving_moments(k n:ℕ){K:Set ℝ}(kc:IsCompact K){ξ η:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq η=1)(ε:ℝ)
    {B:PV→ℝ}{A:PV→ℂ}(sr:ContDiff ℝ ∞ B)(sf:ContDiff ℝ ∞ A)(wf:∀p:ℝ,window (fun x=>A (p,x))):
    ∃C:ℝ,0≤C ∧ ∀p∈K,∀X Y:Frame,ε≤columnMis X Y ξ (antipode η)→∀m:ℕ,
      ‖obs (n+1) p X Y ξ η (m+1) (fun x=>A (p,x))‖≤C*(∫u,denP X Y u) ∧
      ((m+1:ℕ):ℝ)^k*‖obs (n+1) p X Y ξ η (m+1) (dark k ξ (antipode η) (fun x=>B (p,x)) (fun x=>A (p,x)))‖≤C*(∫u,denP X Y u):=by
  let H(q:PV):ℂ:=(B q:ℂ)*A q
  obtain ⟨b,bp,hb⟩:=sampled_bound (ξ:=ξ) (χ:=antipode η) (ε:=ε) kc sf wf
  obtain ⟨a,ap,ha⟩:=sampled_bound (ξ:=ξ) (χ:=antipode η) (ε:=ε) (F:=H) kc ((smLift sr).mul sf) (fun p=>prod_window _ (wf p))
  let E:ℝ:=2^k*k.factorial
  refine ⟨max b (E*a),bp.trans (le_max_left ..),?_⟩
  intro p pk X Y mis m
  let F:=fun x:V=>A (p,x);let R:=fun x:V=>B (p,x);let G:=fun x:V=>H (p,x)
  let ρ:=denP X Y;let f:=Kchart (n+1) p X Y ξ η
  have normF(u:ℂ):‖f u‖=‖Q ξ (antipode η) (Aparam X Y u)‖^(n+1):=face_norm _ _ _ _ (chart_ne _) _ _
  have ceiling(u:ℂ):‖Q ξ (antipode η) (Aparam X Y u)‖≤1:=Qle _ _ (chart_ne u) ux uy
  have r0(u:ℂ):0≤ρ u:=(denP_pos X Y u).le
  have bound(u:ℂ):‖f u^(m+1)*amplitude X Y F u‖ ≤ max b (E*a)*ρ u:=by
    change ‖f u^(m+1)*((ρ u:ℂ)*F (Aparam X Y u))‖≤_
    rw [norm_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg (r0 u)]
    have pow:‖f u‖^(m+1)≤1:=pow_le_one₀ (norm_nonneg _) (by rw [normF];exact pow_le_one₀ (norm_nonneg _) (ceiling u))
    calc _ ≤ ρ u*‖F (Aparam X Y u)‖:=mul_le_of_le_one_left (mul_nonneg (r0 u) (norm_nonneg _)) pow
         _ ≤ _:=by rw [mul_comm];exact mul_le_mul_of_nonneg_right ((hb p pk X Y mis u).trans (le_max_left ..)) (r0 u)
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
      _ ≤ (E*a)*ρ u:=mul_le_mul_of_nonneg_right (mul_le_mul (peak_damping cp c1 m k) (ha p pk X Y mis u) (norm_nonneg _) (by positivity)) (r0 u)
      _ ≤ _:=mul_le_mul_of_nonneg_right (le_max_right ..) (r0 u)
#print axioms moving_moments
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved.MovingLabel
