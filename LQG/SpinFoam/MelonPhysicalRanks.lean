import LQG.SpinFoam.MelonVertexParity
import LQG.SpinFoam.MelonRankChannels
import LQG.SpinFoam.EdgeChannelInterval

/-! Attach the checked integer rank formulas to the actual invariant
subspaces of the four sewn tetrahedra. Their product dimension is
uniformly bounded by the product of the four external dimensions.
No bound on the noncompact booster sum is inferred from this alone. -/
namespace LQG.SpinFoam.Melon
open Finset
noncomputable section

lemma arithmetic_rank_eq (a b c d : ℕ) :
    Edge.closedRank a b c d = ChannelArithmetic.rank a b c d := rfl

lemma node_spin_table (n : Spins) (b : External→ℕ) :
    Edge.labelsAt (degreeAt n b) 0 = ![n f01,n f02,n f03,b f04] ∧
    Edge.labelsAt (degreeAt n b) 1 = ![n f01,n f12,n f13,b f14] ∧
    Edge.labelsAt (degreeAt n b) 2 = ![n f02,n f12,n f23,b f24] ∧
    Edge.labelsAt (degreeAt n b) 3 = ![n f03,n f13,n f23,b f34] := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> rfl

lemma actual_rank_table (n : Spins) (b : External→ℕ) :
    Edge.labelRank (degreeAt n b) 0 = BulkParity.r0 (integerBoundary b) (integerLabels n) ∧
    Edge.labelRank (degreeAt n b) 1 = BulkParity.r1 (integerBoundary b) (integerLabels n) ∧
    Edge.labelRank (degreeAt n b) 2 = BulkParity.r2 (integerBoundary b) (integerLabels n) ∧
    Edge.labelRank (degreeAt n b) 3 = BulkParity.r3 (integerBoundary b) (integerLabels n) := by
  obtain ⟨h0,h1,h2,h3⟩ := node_spin_table n b
  simp only [Edge.labelRank,Edge.true_edge_rank,h0,h1,h2,h3,
    arithmetic_rank_eq,BulkParity.r0,BulkParity.r1,BulkParity.r2,BulkParity.r3,
    integerBoundary,integerLabels]
  rfl

def trueSewnRank (n : Spins) (b : External→ℕ) : ℕ :=
  ∏ i : Fin 4, Edge.labelRank (degreeAt n b) i.castSucc

theorem true_rank_eq (n : Spins) (b : External→ℕ) :
    trueSewnRank n b = BulkParity.sewnRank (integerBoundary b) (integerLabels n) := by
  obtain ⟨h0,h1,h2,h3⟩ := actual_rank_table n b
  unfold trueSewnRank BulkParity.sewnRank
  simp [Fin.prod_univ_succ,h0,h1,h2,h3,mul_assoc]

theorem physical_channel_cap (n : Spins) (b : External→ℕ) :
    trueSewnRank n b ≤ (b f04+1)*(b f14+1)*(b f24+1)*(b f34+1) := by
  rw [true_rank_eq]
  exact BulkParity.sewn_rank_bound (integerBoundary b) (integerLabels n)

theorem physical_vacuum_rank (n : Spins) :
    trueSewnRank n (fun _=>0) = 1 ↔ BulkParity.faceTriples (BulkParity.opposite (integerLabels n)) := by
  rw [true_rank_eq]
  exact BulkParity.vacuum_face_support (integerLabels n)

#print axioms physical_channel_cap
#print axioms physical_vacuum_rank
end
end LQG.SpinFoam.Melon
