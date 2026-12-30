import LQG.SpinFoam.RepairActualCompactBoostHilbertDerivative
import LQG.SpinFoam.RepairActualBoostCompactBridge
import LQG.SpinFoam.RepairCompactBoostHasDerivAt
import LQG.SpinFoam.RepairCompactBoostSelection

/-! Exact adjacent K-selection of the actual normalized principal
boost derivative. The original Lorentz plane action and its compact
transport have already been constructed. Its full-Hilbert derivative
is the checked actual degree-(l+2) polynomial; skewness removes all
lower nonadjacent types. -/
noncomputable section
namespace LQG.SpinFoam.CompactBoostDerivative
open Complex Matrix Finset MeasureTheory Filter
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam.CompactCarrier LQG.SpinFoam.CompactChartMeasure
open LQG.SpinFoam.Magnetic
open scoped Matrix ComplexConjugate InnerProductSpace Topology
set_option maxHeartbeats 250000

lemma actual_physicalBoost_velocity_zero(l:ℕ)(p:ℝ)(i j:I l):
    physicalBoostVelocity l p i j 0=compactBoostDerivative l p i j:=by
  ext g
  have h:HasDerivAt (fun t=>physicalBoostFunction l p i j t g)
      (physicalBoostVelocity l p i j 0 g) 0:=
    (boostFactor_deriv_all l p 0 g).mul (rawPoly_deriv_all l i j 0 g)
  simp_rw [physicalBoostFunction_exact] at h
  exact h.unique (actual_compact_boost_hasDerivAt l p g i j)

def compactVelocity (n:ℕ)(p:ℝ)(s:Selected (n:ℤ)):Hilbert :=
  CompactCarrier.scale s.val • embedding (compactBoostDerivative s.val.twiceJ p s.val.src s.val.tgt)

/-- Norm derivative of the original principal plane boost in its actual
unitarily equivalent compact Hilbert realization. -/
theorem actual_compact_unitary_derivative (n:ℕ)(p:ℝ)(s:Selected (n:ℤ)):
    HasDerivAt (fun t:ℝ=>planeToCompact n p (actualBoost n p t (selectedChart n p s)))
      (compactVelocity n p s) 0:=by
  have E(t:ℝ):planeToCompact n p (actualBoost n p t (selectedChart n p s))=
      CompactCarrier.scale s.val•embedding (physicalBoostFunction s.val.twiceJ p s.val.src s.val.tgt t):=
    actual_boost_compact_bridge n p t s _ (physicalBoostFunction_exact s.val.twiceJ p s.val.src s.val.tgt t)
  simp_rw [E]
  unfold compactVelocity
  rw [←actual_physicalBoost_velocity_zero]
  exact (actual_physicalBoost_hilbert_deriv s.val.twiceJ p s.val.src s.val.tgt 0).const_smul (CompactCarrier.scale s.val)

theorem actual_compact_pair_skew (n:ℕ)(p:ℝ)(s r:Selected (n:ℤ)):
    ⟪CompactCarrier.state s.val,compactVelocity n p r⟫_ℂ+
      ⟪compactVelocity n p s,CompactCarrier.state r.val⟫_ℂ=0:=by
  have h:HasDerivAt (fun t:ℝ=>⟪planeToCompact n p (actualBoost n p t (selectedChart n p s)),
    planeToCompact n p (actualBoost n p t (selectedChart n p r))⟫_ℂ) _ 0:=
      (actual_compact_unitary_derivative n p s).inner ℂ (actual_compact_unitary_derivative n p r)
  rw [actualBoost_zero,actualBoost_zero,actual_selected_transport,actual_selected_transport] at h
  simp_rw [(planeToCompact n p).inner_map_map,actualBoost_inner] at h
  exact h.unique (hasDerivAt_const 0 (⟪selectedChart n p s,selectedChart n p r⟫_ℂ))

theorem actual_compact_pair_upper (n:ℕ)(p:ℝ)(s r:Selected (n:ℤ))
    (h:r.val.twiceJ+2<s.val.twiceJ):
    ⟪CompactCarrier.state s.val,compactVelocity n p r⟫_ℂ=0:=by
  rw [compactVelocity,inner_smul_right,actual_compact_derivative_upper _ _ _ _ _ h,mul_zero]

/-- True boost generator has exactly the allowed adjacent-type matrix
support, both directions. This follows from its actual derivative and
unitarity rather than assigning a symmetric sparse formal matrix. -/
theorem actual_compact_pair_neighbor (n:ℕ)(p:ℝ)(s r:Selected (n:ℤ))
    (h:r.val.twiceJ+2<s.val.twiceJ ∨ s.val.twiceJ+2<r.val.twiceJ):
    ⟪CompactCarrier.state s.val,compactVelocity n p r⟫_ℂ=0:=by
  rcases h with h|h
  · exact actual_compact_pair_upper n p s r h
  · have h1:=actual_compact_pair_upper n p r s h
    have h2:=actual_compact_pair_skew n p s r
    have hrev:⟪compactVelocity n p s,CompactCarrier.state r.val⟫_ℂ=0:=by
      rw [←inner_conj_symm (𝕜:=ℂ) (compactVelocity n p s) (CompactCarrier.state r.val),h1,map_zero]
    rwa [hrev,add_zero] at h2

#print axioms actual_physicalBoost_velocity_zero
#print axioms actual_compact_unitary_derivative
#print axioms actual_compact_pair_neighbor
end LQG.SpinFoam.CompactBoostDerivative
