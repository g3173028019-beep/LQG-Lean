import LQG.SpinFoam.RepairActualCompactBoostFinite
import LQG.SpinFoam.FrameCartanMidpoint

/-! Strong true principal-plane boost derivatives to second order on
the actual finite K core, using the exact adjacent expansion; no
unspecified generator-domain or matrix truncation. -/
noncomputable section
namespace LQG.SpinFoam.CompactBoostDerivative
open Complex Matrix Finset MeasureTheory Filter
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam.CompactCarrier LQG.SpinFoam.CompactChartMeasure
open LQG.SpinFoam LQG.SpinFoam.Magnetic LQG.SpinFoam.LightlikePort
open scoped Matrix ComplexConjugate InnerProductSpace Topology
set_option maxHeartbeats 250000

def adjacentSelected (n:ℕ)(s:Selected (n:ℤ))(r:{r:Label // r∈adjacentLabels n s}):Selected (n:ℤ):=
  ⟨r.val,adjacentLabels_charge n s r.val r.property⟩

def boostCoeff (n:ℕ)(p:ℝ)(s r:Selected (n:ℤ)):ℂ :=
  ⟪CompactCarrier.state r.val,compactVelocity n p s⟫_ℂ

def planeVelocity (n:ℕ)(p:ℝ)(s:Selected (n:ℤ)):Plane :=
  ∑ r ∈ (adjacentLabels n s).attach,
    boostCoeff n p s (adjacentSelected n s r) • selectedChart n p (adjacentSelected n s r)

theorem planeVelocity_transport (n:ℕ)(p:ℝ)(s:Selected (n:ℤ)):
    planeToCompact n p (planeVelocity n p s)=compactVelocity n p s:=by
  unfold planeVelocity
  rw [map_sum]
  simp_rw [map_smul,actual_selected_transport]
  change (∑ r ∈ (adjacentLabels n s).attach,
    ⟪CompactCarrier.state r.val,compactVelocity n p s⟫_ℂ • CompactCarrier.state r.val)=_
  exact (Finset.sum_attach (adjacentLabels n s) (fun r:Label=>
    ⟪CompactCarrier.state r,compactVelocity n p s⟫_ℂ • CompactCarrier.state r)).trans
    (actual_compact_velocity_expansion n p s).symm

theorem actual_plane_deriv_zero (n:ℕ)(p:ℝ)(s:Selected (n:ℤ)):
    HasDerivAt (fun t:ℝ=>actualBoost n p t (selectedChart n p s)) (planeVelocity n p s) 0:=by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (planeToCompact n p).isometry.isEmbedding.tendsto_nhds_iff.2
  rw [planeVelocity_transport]
  have h:=(actual_compact_unitary_derivative n p s).tendsto_slope_zero
  refine Filter.Tendsto.congr ?_ h
  intro u
  simp only [Function.comp_apply,RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,map_sub]

lemma actual_boost_add (n:ℕ)(p t u:ℝ)(f:Plane):
    actualBoost n p (t+u) f=actualBoost n p t (actualBoost n p u f):=by
  unfold actualBoost
  rw [←cartan_add,mirrorFrame_mul,principalSeries_mul]
  rfl

theorem actual_plane_deriv (n:ℕ)(p t:ℝ)(s:Selected (n:ℤ)):
    HasDerivAt (fun u:ℝ=>actualBoost n p u (selectedChart n p s))
      (actualBoost n p t (planeVelocity n p s)) t:=by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h:=(actual_plane_deriv_zero n p s).tendsto_slope_zero
  have hc:Continuous (actualBoost n p t):=
    (principalSeries (n:ℤ) p (mirrorFrame (cartanFrame t))).continuous
  have he:=(hc.tendsto (planeVelocity n p s)).comp h
  refine Filter.Tendsto.congr ?_ he
  intro u
  simp only [Function.comp_apply,actual_boost_add,zero_add,actualBoost_zero]
  simp only [actualBoost,RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,map_sub]

def planeAcceleration (n:ℕ)(p:ℝ)(s:Selected (n:ℤ)):Plane :=
  ∑ r ∈ (adjacentLabels n s).attach,
    boostCoeff n p s (adjacentSelected n s r) • planeVelocity n p (adjacentSelected n s r)

/-- The true derivative is itself strongly differentiable because
the first actual boost velocity lies in the finite genuine K core. -/
theorem actual_plane_second_deriv (n:ℕ)(p t:ℝ)(s:Selected (n:ℤ)):
    HasDerivAt (fun u:ℝ=>actualBoost n p u (planeVelocity n p s))
      (actualBoost n p t (planeAcceleration n p s)) t:=by
  unfold planeVelocity planeAcceleration
  simp only [actualBoost,map_sum,map_smul]
  apply HasDerivAt.fun_sum
  intro r hr
  exact (actual_plane_deriv n p t (adjacentSelected n s r)).const_smul
    (boostCoeff n p s (adjacentSelected n s r))

#print axioms planeVelocity_transport
#print axioms actual_plane_deriv_zero
#print axioms actual_plane_deriv
#print axioms actual_plane_second_deriv
end LQG.SpinFoam.CompactBoostDerivative
