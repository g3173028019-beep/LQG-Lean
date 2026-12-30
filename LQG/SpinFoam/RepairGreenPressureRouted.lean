import LQG.SpinFoam.RepairPhysicalTagRows
import LQG.SpinFoam.RepairPhysicalMiddleRow
import LQG.SpinFoam.RepairPhysicalSinkRow
import LQG.SpinFoam.RepairPhysicalCapCompression
import LQG.SpinFoam.RepairMixedSidePressureAll

/-! Direct transfer of the supplied original GreenPressure routing
endpoint. The physical cap packing interface is kept explicit;
the actual middle/sink tag contraction is checked without imposing
a separate per-color counting bound. -/
namespace LQG.SpinFoam.Edge
open Matrix Finset Complex LightlikePort Magnetic MeasureTheory Filter
open scoped Matrix ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 300000

/-- Send the actual two outgoing magnetic lines into the triple row.
The third input is carried as spectator, including arbitrary correlations. -/
def toSink (a r s q b : ℕ) (v : Fin (q+1) → TwoIx a r → ℂ)
    (t : Ix (fourSpins a r b s)) : TripleIx b s q → ℂ :=
  fun k => (twoTagRow a r b s *ᵥ v k.2) (k.1,t)

def routedEnergy (a r s q : ℕ) (M S : Finset ℕ) (v : Fin (q+1) → TwoIx a r → ℂ) : ℝ :=
  ∑ b ∈ M, ∑ t : Ix (fourSpins a r b s), ∑ c ∈ S,
    vecSq (tripleTagRow b s q c *ᵥ toSink a r s q b v t)

theorem middle_sink_bound (a r s q L : ℕ) (M S : Finset ℕ)
    (hS : ∀ c ∈ S, L ≤ c) (v : Fin (q+1) → TwoIx a r → ℂ) :
    routedEnergy a r s q M S v ≤ ((L:ℝ)+1)⁻¹ * ∑ i, vecSq (v i) := by
  have regroup (b : ℕ) :
      (∑ t : Ix (fourSpins a r b s), vecSq (toSink a r s q b v t)) =
      ∑ i, vecSq (twoTagRow a r b s *ᵥ v i) := by
    let g (t : Ix (fourSpins a r b s)) (x : TwoIx b s) (i : Fin (q+1)) :=
      ‖(twoTagRow a r b s *ᵥ v i) (x,t)‖^2
    calc
      _ = ∑ t, ∑ x, ∑ i, g t x i := by
        apply sum_congr rfl
        intro t _
        unfold vecSq
        rw [Fintype.sum_prod_type] <;> rfl
      _ = ∑ x, ∑ t, ∑ i, g t x i := sum_comm
      _ = ∑ x, ∑ i, ∑ t, g t x i := sum_congr rfl (fun _ _ => sum_comm)
      _ = ∑ i, ∑ x, ∑ t, g t x i := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro i _
        unfold vecSq
        conv_rhs => rw [Fintype.sum_prod_type]
  unfold routedEnergy
  calc
    _ ≤ ∑ b ∈ M, ∑ t : Ix (fourSpins a r b s),
        ((L:ℝ)+1)⁻¹ * vecSq (toSink a r s q b v t) :=
      sum_le_sum fun b _ => sum_le_sum fun t _ =>
        actual_sink_tag_row_norm b s q L S hS _
    _ = ((L:ℝ)+1)⁻¹ * ∑ i, ∑ b ∈ M, vecSq (twoTagRow a r b s *ᵥ v i) := by
      simp_rw [← Finset.mul_sum, regroup]
      exact congrArg (fun y : ℝ => ((L:ℝ)+1)⁻¹ * y) sum_comm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => actual_middle_tag_row_norm a r s M (v i)) (by positivity)

open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
attribute [local instance] Classical.decEq

theorem routed_cap_bound {N : Type*} [Fintype N] {B : N → Type*} [∀ n, Fintype (B n)]
    (h : ℕ) (m : Fin 3 → ℕ) (out : N → Fin 3 → ℕ)
    (src : intertwinerSpace (capSpins h m))
    (caps : ∀ n, B n → intertwinerSpace (capSpins h (out n)))
    (G : Rest h m →L[ℂ] PiLp 2 (fun n => Rest h (out n)))
    (γ R : ℝ) (u w : SU2compact)
    (hsrc : ∑ p : Ix (capSpins h m),src.val p*conj (src.val p)=1)
    (htags : ∀ n (i j : B n),
      ∑ p : Ix (capSpins h (out n)),(caps n i).val p*conj ((caps n j).val p)=
        if i=j then 1 else 0)
    (a r s q L : ℕ) (M S : Finset ℕ) (hS : ∀ c ∈ S, L ≤ c)
    (v : Fin (q+1) → TwoIx a r → ℂ)
    (packing : ‖G‖^2 ≤ routedEnergy a r s q M S v) :
    ‖capCompression h m out src caps G (rotatedCarrier γ R h u w)‖ ≤
      (∑ k : Fin (h+1),‖magneticTransfer γ R h k‖) *
        Real.sqrt (((L:ℝ)+1)⁻¹ * ∑ i, vecSq (v i)) / ((h:ℝ)+1) := by
  have hv := Real.sqrt_le_sqrt (packing.trans (middle_sink_bound a r s q L M S hS v))
  rw [Real.sqrt_sq (norm_nonneg _)] at hv
  exact (actual_rotated_cap_compression h m out src caps G γ R u w hsrc htags).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity))

end
end LQG.SpinFoam.Edge

namespace LQG.SpinFoam.RepairMixedSidePressure
theorem exponential_pressure (x : X) (b : Branch) (g : Gains x) (p : Polygon x b) :
    Real.exp (cost x) / Real.exp (gain x) ≤
      Real.exp (-(2*x 9+surplus x/96)) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.mpr (by linarith [strict_gain x b g p])
end LQG.SpinFoam.RepairMixedSidePressure


#print axioms LQG.SpinFoam.Edge.middle_sink_bound
#print axioms LQG.SpinFoam.Edge.routed_cap_bound
#print axioms LQG.SpinFoam.RepairMixedSidePressure.exponential_pressure
