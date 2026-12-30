import LQG.SpinFoam.RepairActualChartBoostFlow
import LQG.SpinFoam.RepairActualGreenOriginBoostSkew
namespace LQG.SpinFoam.CompactBoostDerivative
open Complex Matrix Finset MeasureTheory Filter
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam LQG.SpinFoam.Magnetic LQG.SpinFoam.LightlikePort
open LQG.SpinFoam.CompactCarrier LQG.SpinFoam.CompactCarrierChart
open LQG.SpinFoam.CompactChartMeasure LQG.Kinematics
open scoped Matrix ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 250000

lemma rawBoost_right_circle(g:SU2)(t:ℝ)(u:Circle):
    rawBoost (g*Flux.torus u) t=rawBoost g t*(Flux.torus u).val:=by
  ext i j
  unfold rawBoost
  change ((Real.exp (t*signFactor i j):ℝ):ℂ)*(g.val*(Flux.torus u).val) i j=_
  simp only [Flux.torus,Matrix.mul_diagonal,Matrix.of_apply]
  ring

lemma compactMass_right_circle(g:SU2)(t:ℝ)(u:Circle):
    compactMass (g*Flux.torus u) t=compactMass g t:=by
  have hu:normSq (u:ℂ)=1:=by rw [normSq_eq_norm_sq,Circle.norm_coe,one_pow]
  unfold compactMass
  change Real.exp t*normSq ((g.val*(Flux.torus u).val) 0 0)+
    Real.exp (-t)*normSq ((g.val*(Flux.torus u).val) 1 0)=_
  simp only [Flux.torus,Matrix.mul_diagonal,Matrix.cons_val_zero,normSq_mul,hu,mul_one]

lemma actual_compact_boost_circle(n:ℕ)(p t:ℝ)(s:Selected (n:ℤ))(g:SU2)(u:Circle):
    compactBoostColumn s.val.twiceJ p (g*Flux.torus u) s.val.src s.val.tgt t=
    (u:ℂ)^n*compactBoostColumn s.val.twiceJ p g s.val.src s.val.tgt t:=by
  unfold compactBoostColumn
  rw [compactMass_right_circle,rawBoost_right_circle,Lightlike.SU2.spinMat_mul]
  change _ * (Lightlike.SU2.spinMat s.val.twiceJ (rawBoost g t)*D s.val.twiceJ (Flux.torus u)) s.val.src s.val.tgt=_
  rw [torus_circle_matrix,Matrix.mul_diagonal]
  have hi:=actual_type_index n s
  have hminus:s.val.twiceJ-s.val.tgt.val=n+s.val.tgt.val:=by omega
  rw [hminus,Circle.coe_inv,pow_add,mul_assoc ((u:ℂ)^n),←mul_pow,
    mul_inv_cancel₀ (Circle.coe_ne_zero u),one_pow,mul_one]
  ring

lemma actual_compact_boost_section(n:ℕ)(p t:ℝ)(s:Selected (n:ℤ))(g:SU2)(hg:g.val 0 0≠0):
    compactBoostColumn s.val.twiceJ p g s.val.src s.val.tgt t=
      unitPhase g^n*compactBoostColumn s.val.twiceJ p (chartLift (coord g)) s.val.src s.val.tgt t:=by
  have h:=actual_compact_boost_circle n p t s (chartLift (coord g)) (phaseCircle g hg)
  rw [←actual_chart_fibre g hg] at h
  exact h

theorem actual_boost_chart_ae(n:ℕ)(p t:ℝ)(s:Selected (n:ℤ)):
    actualBoost n p t (selectedChart n p s)=ᵐ[volume] fun z=> 
      (((Real.sqrt ((s.val.twiceJ:ℝ)+1)/Real.sqrt Real.pi:ℝ):ℂ)*
       (phaseWeight p (1+‖z‖^2)*compactBoostColumn s.val.twiceJ p (chartLift z) s.val.src s.val.tgt t)):=by
  let X:=mirrorFrame (cartanFrame t)
  have h:=ae_eq_comp_mob X (chartColumn_ae s.val.twiceJ p s.val.src s.val.tgt)
  unfold actualBoost
  filter_upwards [coeFn_principalSeries (n:ℤ) p X (selectedChart n p s),h] with z h1 h2
  rw [h1]
  change mult (n:ℤ) p (den X z)*selectedChart n p s (mob X z)=_
  simp only [Function.comp_apply] at h2
  rw [show selectedChart n p s (mob X z)=_ from h2]
  unfold X
  rw [mirrored_cartan_den,mirrored_cartan_mob]
  change _*(_*rawColumn s.val.twiceJ p s.val.src s.val.tgt (shiftedChart t z))=_
  rw [mul_left_comm,actual_chart_flow]

/-- The genuine unitary plane principal boost, carried by the exact
full-Haar chart isometry, is the actual normalized compact polynomial
flow (pointwise off the measure-zero chart pole). -/
theorem actual_boost_compact_bridge(n:ℕ)(p t:ℝ)(s:Selected (n:ℤ))(F:FunSpace)
    (hF:∀g,F g=compactBoostColumn s.val.twiceJ p g s.val.src s.val.tgt t):
    planeToCompact n p (actualBoost n p t (selectedChart n p s))=
      CompactCarrier.scale s.val•embedding F:=by
  let f:=actualBoost n p t (selectedChart n p s)
  apply Lp.ext
  have h1:=planeToCompact_ae n p f
  have h2:=chart_quasiPreserving.ae_eq_comp (actual_boost_chart_ae n p t s)
  have h3:=Lp.coeFn_smul (CompactCarrier.scale s.val) (embedding F)
  have h4:=ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H F
  filter_upwards [h1,h2,h3,h4,chart_pole_null] with g hg1 hg2 hg3 hg4 hg
  simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply] at hg3 hg2
  change (planeToCompact n p f:Hilbert) g=_
  rw [hg1,hg2,hg3,hg4,hF,actual_compact_boost_section n p t s g hg]
  unfold liftWeight CompactCarrier.scale
  have hp:phaseWeight p (1+‖coord g‖^2)≠0:=by
    unfold phaseWeight
    exact div_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast (by positivity : (0:ℝ)<1+‖coord g‖^2).ne')
  have hpi:(Real.sqrt Real.pi:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  push_cast
  field_simp [hp,hpi]

#print axioms actual_compact_boost_section
#print axioms actual_boost_compact_bridge
end
end LQG.SpinFoam.CompactBoostDerivative
