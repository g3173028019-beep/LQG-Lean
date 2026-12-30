import LQG.SpinFoam.RepairActualPlaneBoostSecond
import LQG.SpinFoam.RepairCompactBoostHilbertBridge

/-! The actual compact-section C² derivative used by the Green form:
the form need not yet be Hilbert-bounded. We take derivatives in the
sup norm of the genuine continuous SU2 carrier and recover the exact
finite adjacent generator chain through the injective full-support
Haar embedding. -/
noncomputable section
namespace LQG.SpinFoam.CompactBoostDerivative
open Complex Matrix Finset MeasureTheory Filter
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam.CompactCarrier LQG.SpinFoam.CompactChartMeasure
open LQG.SpinFoam LQG.SpinFoam.Magnetic LQG.SpinFoam.LightlikePort
open scoped Matrix ComplexConjugate InnerProductSpace Topology
set_option maxHeartbeats 250000

theorem actual_physicalBoost_compact_deriv (l:ℕ)(p:ℝ)(i j:I l)(t:ℝ):
    HasDerivAt (physicalBoostFunction l p i j) (physicalBoostVelocity l p i j t) t:=by
  apply compact_deriv
  · exact (physicalBoostVelocityJoint l p i j).curry.continuous
  · intro s g
    exact (boostFactor_deriv_all l p s g).mul (rawPoly_deriv_all l i j s g)

def compactCurve (n:ℕ)(p:ℝ)(s:Selected (n:ℤ))(t:ℝ):FunSpace :=
  CompactCarrier.scale s.val • physicalBoostFunction s.val.twiceJ p s.val.src s.val.tgt t

def compactCurveVelocity (n:ℕ)(p:ℝ)(s:Selected (n:ℤ))(t:ℝ):FunSpace :=
  CompactCarrier.scale s.val • physicalBoostVelocity s.val.twiceJ p s.val.src s.val.tgt t

theorem actual_compact_curve_deriv (n:ℕ)(p t:ℝ)(s:Selected (n:ℤ)):
    HasDerivAt (compactCurve n p s) (compactCurveVelocity n p s t) t:=
  (actual_physicalBoost_compact_deriv s.val.twiceJ p s.val.src s.val.tgt t).const_smul
    (CompactCarrier.scale s.val)

theorem compactCurve_transport (n:ℕ)(p t:ℝ)(s:Selected (n:ℤ)):
    embedding (compactCurve n p s t)=planeToCompact n p (actualBoost n p t (selectedChart n p s)):=by
  unfold compactCurve
  rw [map_smul,actual_boost_compact_bridge n p t s _ (physicalBoostFunction_exact s.val.twiceJ p s.val.src s.val.tgt t)]

theorem compactCurveVelocity_transport (n:ℕ)(p t:ℝ)(s:Selected (n:ℤ)):
    embedding (compactCurveVelocity n p s t)=planeToCompact n p (actualBoost n p t (planeVelocity n p s)):=by
  have h1:HasDerivAt (fun u=>embedding (compactCurve n p s u))
      (embedding (compactCurveVelocity n p s t)) t:=
    (embedding.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (actual_compact_curve_deriv n p t s)
  simp_rw [compactCurve_transport] at h1
  have h2:HasDerivAt (fun u=>planeToCompact n p (actualBoost n p u (selectedChart n p s)))
      (planeToCompact n p (actualBoost n p t (planeVelocity n p s))) t:=
    ((planeToCompact n p).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (actual_plane_deriv n p t s)
  exact h1.unique h2

theorem compactCurveVelocity_expansion (n:ℕ)(p t:ℝ)(s:Selected (n:ℤ)):
    compactCurveVelocity n p s t=∑r ∈ (adjacentLabels n s).attach,
       boostCoeff n p s (adjacentSelected n s r) • compactCurve n p (adjacentSelected n s r) t:=by
  apply ContinuousMap.toLp_injective (p:=2) (𝕜:=ℂ) H
  change embedding _=embedding _
  rw [compactCurveVelocity_transport,map_sum]
  have he:actualBoost n p t (planeVelocity n p s)= ∑r∈(adjacentLabels n s).attach,
      boostCoeff n p s (adjacentSelected n s r) •
        actualBoost n p t (selectedChart n p (adjacentSelected n s r)):=by
    unfold actualBoost planeVelocity
    simp only [map_sum,map_smul]
  rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul,map_smul,compactCurve_transport]

def compactCurveAcceleration (n:ℕ)(p:ℝ)(s:Selected (n:ℤ))(t:ℝ):FunSpace :=
  ∑r ∈ (adjacentLabels n s).attach,
    boostCoeff n p s (adjacentSelected n s r) • compactCurveVelocity n p (adjacentSelected n s r) t

/-- The genuine compact original boost has its strong sup-norm second
derivative, through the actual two finite adjacent sums. This is the
topology used to differentiate the true weighted Green form. -/
theorem actual_compact_curve_second_deriv(n:ℕ)(p t:ℝ)(s:Selected (n:ℤ)):
    HasDerivAt (compactCurveVelocity n p s) (compactCurveAcceleration n p s t) t:=by
  have E:compactCurveVelocity n p s=(fun u:ℝ=>∑r∈(adjacentLabels n s).attach,
       boostCoeff n p s (adjacentSelected n s r) • compactCurve n p (adjacentSelected n s r) u):=
    funext (fun u=>compactCurveVelocity_expansion n p u s)
  rw [E]
  unfold compactCurveAcceleration
  apply HasDerivAt.fun_sum
  intro r _
  exact (actual_compact_curve_deriv n p t (adjacentSelected n s r)).const_smul
    (boostCoeff n p s (adjacentSelected n s r))

theorem compactCurve_zero(n:ℕ)(p:ℝ)(s:Selected (n:ℤ)):
    compactCurve n p s 0=CompactCarrier.scale s.val • coefficientC s.val:=by
  unfold compactCurve
  congr 1
  ext g
  have he:rawBoost g 0=g.val:=by ext u v; simp [rawBoost]
  rw [physicalBoostFunction_exact,compactMass_zero,ofReal_one,Complex.one_cpow,one_mul,he]
  rfl

theorem compactCurveVelocity_zero(n:ℕ)(p:ℝ)(s:Selected (n:ℤ)):
    compactCurveVelocity n p s 0=
      CompactCarrier.scale s.val • compactBoostDerivative s.val.twiceJ p s.val.src s.val.tgt:=by
  unfold compactCurveVelocity
  rw [actual_physicalBoost_velocity_zero]

#print axioms actual_physicalBoost_compact_deriv
#print axioms compactCurveVelocity_expansion
#print axioms actual_compact_curve_second_deriv
end LQG.SpinFoam.CompactBoostDerivative
