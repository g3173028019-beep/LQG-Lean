import LQG.Phenomenology.GowdyOriginalFockRowsRepair
open scoped BigOperators ENNReal
open Set
namespace LQG.Phenomenology.GowdyOriginalFockRepair
set_option maxHeartbeats 350000
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
/-- Actual all-occupation annihilation row norm equals the genuine
normalized occupation expectation, by the full configuration equivalence. -/
theorem original_annihilation_graph (m : Mode) (f : Fock) :
    Summable (fun q : Occ => ‖annihilate m f q‖^2) ∧
    (∑' q : Occ, ‖annihilate m f q‖^2) = ∑' q : Occ, numberTerm f m q := by
  have hz : ∀ q : Occ, m∉q → numberTerm f m q = 0 := fun q h => by
    simp [numberTerm, Multiset.count_eq_zero_of_notMem h]
  have h := (reindex_zero_complement (fun q : Occ => m∈q) (addParticleEquiv m)
    (numberTerm f m) hz).mp (number_row_summable f m)
  have he : ∀ q : Occ, ‖annihilate m f q‖^2 = numberTerm f m ((addParticleEquiv m q).1) :=
    annihilate_row_sq m f
  refine ⟨h.congr (fun q => (he q).symm), ?_⟩
  calc
    (∑' q : Occ, ‖annihilate m f q‖^2) =
      ∑' q : Occ, numberTerm f m ((addParticleEquiv m q).1) := tsum_congr he
    _ = _ := reindex_zero_complement_tsum (fun q : Occ => m∈q) (addParticleEquiv m) (numberTerm f m) hz

/-- The actual creation graph contains exactly the normalized vacuum norm
in addition to the same occupation expectation. -/
theorem original_creation_graph (m : Mode) (f : Fock) :
    Summable (fun q : Occ => ‖create m f q‖^2) ∧
    (∑' q : Occ, ‖create m f q‖^2) =
      (∑' q : Occ, numberTerm f m q)+(∑' q : Occ, ‖normalized f q‖^2) := by
  have hz : ∀ q : Occ, m∉q → ‖create m f q‖^2 = 0 := fun q h => by
    simp [create_row_zero m f q h]
  have hs := (number_row_summable f m).add (normalized_square_bound f).1
  have he : ∀ q : Occ, ‖create m f ((addParticleEquiv m q).1)‖^2 =
      numberTerm f m q+‖normalized f q‖^2 := create_row_sq_occupied m f
  have happ := hs.congr (fun q => (he q).symm)
  refine ⟨(reindex_zero_complement (fun q : Occ => m∈q) (addParticleEquiv m)
    (fun q : Occ => ‖create m f q‖^2) hz).mpr happ, ?_⟩
  calc
    (∑' q : Occ, ‖create m f q‖^2) =
      ∑' q : Occ, ‖create m f ((addParticleEquiv m q).1)‖^2 :=
      (reindex_zero_complement_tsum _ _ _ hz).symm
    _ = ∑' q : Occ, (numberTerm f m q+‖normalized f q‖^2) := tsum_congr he
    _ = _ := (number_row_summable f m).tsum_add (normalized_square_bound f).1

#print axioms original_annihilation_graph
#print axioms original_creation_graph
end LQG.Phenomenology.GowdyOriginalFockRepair
