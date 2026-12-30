import LQG.Phenomenology.GowdyOriginalFockBasisRepair
open scoped BigOperators ENNReal
open Set
namespace LQG.Phenomenology.GowdyOriginalFockRepair
set_option maxHeartbeats 600000
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Nonnegative summation bridge applied below to the original occupation
energy column. This keeps the Fubini reindexing independent of expensive
definitional unfolding of the physical lp type. -/
theorem nonnegative_matrix_energy {I J : Type*} (W : I → J → ℝ) (B : J → ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (hB : Summable B)
    (hcol : ∀ j, Summable (fun i => W i j))
    (hbd : ∀ j, (∑' i, W i j) ≤ B j) :
    (∀ i, Summable (W i)) ∧
    Summable (fun i => ∑' j, W i j) ∧
    (∑' i, ∑' j, W i j) ≤ ∑' j, B j := by
  have hs : Summable (fun j : J => ∑' i : I, W i j) :=
    hB.of_nonneg_of_le (fun j => tsum_nonneg (fun i => hW i j)) hbd
  have hprod : Summable (fun p : J × I => W p.2 p.1) :=
    (summable_prod_of_nonneg (f := fun p : J × I => W p.2 p.1)
      (fun p => hW p.2 p.1)).mpr ⟨hcol, hs⟩
  have hrev : Summable (fun p : I × J => W p.1 p.2) := hprod.prod_symm
  obtain ⟨hr,hc⟩ := (summable_prod_of_nonneg
    (f := fun p : I × J => W p.1 p.2) (fun p => hW p.1 p.2)).mp hrev
  refine ⟨hr,hc, ?_⟩
  have hcomm : (∑' i : I, ∑' j : J, W i j) = ∑' j : J, ∑' i : I, W i j :=
    (Summable.tsum_comm (f := W) hrev).symm
  rw [hcomm]
  exact hs.tsum_le_tsum hbd hB

/-- The actual physical weighted number sum is now obtained from the
already proved actual finite-energy occupation column, not assumed. -/
theorem weighted_number_total (f : Fock) :
    (∀ m : Mode, Summable (fun q : Occ => weightedNumber f m q)) ∧
    Summable (fun m : Mode => ∑' q : Occ, weightedNumber f m q) ∧
    (∑' m : Mode, ∑' q : Occ, weightedNumber f m q) ≤ ‖f‖^2 := by
  have hc : ∀ q : Occ, (∑' m : Mode, weightedNumber f m q) ≤ ‖f q‖^2 := by
    intro q
    rw [(occupation_energy_column f q).2, normalized_norm_sq, ← mul_div_assoc]
    apply (div_le_iff₀ (by linarith [energy_nonneg q] : 0 < 1+energy q)).2
    nlinarith [sq_nonneg ‖f q‖]
  have h := nonnegative_matrix_energy (weightedNumber f) (fun q : Occ => ‖f q‖^2)
      (weightedNumber_nonneg f) (fock_square_summable f)
      (fun q => (occupation_energy_column f q).1) hc
  rw [fock_norm_sq f] at h
  exact h

/-- The all-occupation number row for each signed mode really is summable. -/
theorem number_row_summable (f : Fock) (m : Mode) :
    Summable (fun q => numberTerm f m q) :=
  ((weighted_number_total f).1 m).of_nonneg_of_le (numberTerm_nonneg f m) (fun q => by
    unfold numberTerm weightedNumber
    rw [mul_assoc]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (freq_one_le m)
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))


#print axioms weighted_number_total
#print axioms number_row_summable
end LQG.Phenomenology.GowdyOriginalFockRepair
