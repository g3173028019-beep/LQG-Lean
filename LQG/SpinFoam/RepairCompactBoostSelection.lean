import LQG.SpinFoam.RepairCompactBoostDegree
import LQG.SpinFoam.RepairCompactCarrierColumns
namespace LQG.SpinFoam.CompactBoostDerivative
open Complex Matrix Finset
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam.CompactCarrier
open scoped Matrix InnerProductSpace
noncomputable section

lemma packet_spin_le : ∀ (n:ℕ)(p:Packet n),(tag n p).twiceJ≤n
  | 0,p=>by simp [tag]
  | 1,p=>by simp [tag]
  | n+2,.inl p=>by simp [tag]
  | n+2,.inr p=>by simpa [tag] using (packet_spin_le n p).trans (Nat.le_add_right n 2)

theorem degree_higher_orthogonal (r:Label)(n:ℕ)(h:n<r.twiceJ)
    (f:FunSpace)(hf:f∈degree n):
    ⟪CompactCarrier.state r,embedding f⟫_ℂ=0:=by
  rw [←exact_packet] at hf
  have hz:∀ f∈Submodule.span ℂ (Set.range (fun p:Packet n=>coefficientC (tag n p))),
      ⟪CompactCarrier.state r,embedding f⟫_ℂ=0:=by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p,rfl⟩:=hx
      rw [CompactCarrier.state,inner_smul_left,CompactCarrier.unscaled_inner]
      have hn:tag n p≠r:=by intro e;have H:=packet_spin_le n p;rw [e] at H;omega
      simp [hn]
    | zero => simp
    | add x y hx hy hx' hy' => rw [map_add,inner_add_right,hx',hy',add_zero]
    | smul c x hx hx' => rw [map_smul,inner_smul_right,hx',mul_zero]
  exact hz f hf

/-- The true polynomial compact principal boost derivative cannot
couple upwards across more than one K-type. This is a physical
matrix coefficient selection, deduced from the exact actual
homogeneous SU2 Peter-Weyl finite packet, not an assumed rule. -/
theorem actual_compact_derivative_upper (l:ℕ)(p:ℝ)(i j:I l)(s:Label)
    (h:l+2<s.twiceJ):
    ⟪CompactCarrier.state s,embedding (compactBoostDerivative l p i j)⟫_ℂ=0:=
  degree_higher_orthogonal s (l+2) h _ (actual_compact_boost_derivative_degree l p i j)

#print axioms actual_compact_derivative_upper
end
end LQG.SpinFoam.CompactBoostDerivative
