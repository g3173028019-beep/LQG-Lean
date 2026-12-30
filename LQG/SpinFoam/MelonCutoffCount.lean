import LQG.SpinFoam.MelonBoundaryThickening
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite-shell counting measures with arbitrary fixed exterior labels.
The two explicit checked integer translations give finite cardinality
inequalities without any asymptotic expansion or cancellation
assumptions. The fully saturated channel sector has the same sandwich. -/
namespace LQG.SpinFoam.BulkParity
open Finset
noncomputable section

def labelsEquiv : Labels ≃ (Fin 6→ℕ) where
  toFun n := ![n.l01,n.l02,n.l03,n.l12,n.l13,n.l23]
  invFun f := ⟨f 0,f 1,f 2,f 3,f 4,f 5⟩
  left_inv n := by cases n;rfl
  right_inv f := by funext i;fin_cases i <;>rfl

def grid (K : ℕ) : Finset Labels :=
  (Fintype.piFinset (fun _ : Fin 6 => range (K+1))).map labelsEquiv.symm.toEmbedding

lemma mem_grid (K : ℕ) (n : Labels) :
    n∈grid K ↔ ∀i,labelsEquiv n i≤K := by
  simp only [grid,Finset.mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨f,hf,rfl⟩
    intro i
    rw [labelsEquiv.apply_symm_apply]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf i))
  · intro hn
    exact ⟨labelsEquiv n,Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr
      (Nat.lt_succ_iff.mpr (hn i))),labelsEquiv.symm_apply_apply n⟩

lemma grid_from_total {n : Labels} {K : ℕ} (h : totalLabel n≤K) : n∈grid K := by
  rw [mem_grid]
  intro i
  unfold totalLabel at h
  fin_cases i <;> change _≤K <;> dsimp [labelsEquiv] <;> omega

def cutoff (K : ℕ) : Finset Labels := (grid K).filter (fun n => totalLabel n≤K)

lemma mem_cutoff {n : Labels} {K : ℕ} : n∈cutoff K ↔ totalLabel n≤K := by
  simp only [cutoff,mem_filter]
  exact ⟨fun h=>h.2,fun h=>⟨grid_from_total h,h⟩⟩

def supportCutoff (b : ExteriorLabels) (K : ℕ) : Finset Labels :=
  (cutoff K).filter fun n=>0<sewnRank b n

def saturatedCutoff (b : ExteriorLabels) (K : ℕ) : Finset Labels :=
  (cutoff K).filter fun n=>sewnRank b n=exteriorCap b

def vacuumCutoff (K : ℕ) : Finset Labels := (cutoff K).filter fun n=>sewnRank vacuumBoundary n=1

lemma subset_sat_support (b : ExteriorLabels) (K : ℕ) :
    saturatedCutoff b K ⊆ supportCutoff b K := by
  intro n hn
  simp only [saturatedCutoff,mem_filter] at hn
  simp only [supportCutoff,mem_filter,hn.1,true_and,hn.2,exteriorCap]
  positivity

theorem count_upper (b : ExteriorLabels) (K : ℕ) :
    (supportCutoff b K).card ≤ (vacuumCutoff (K+shiftCost b)).card := by
  apply Finset.card_le_card_of_injOn (shiftInto b)
  · intro n hn
    simp only [supportCutoff,mem_filter,mem_cutoff] at hn
    have H := nonzero_rank_to_shifted_vacuum b n K hn.2 hn.1
    simp only [vacuumCutoff,mem_filter,mem_cutoff]
    exact ⟨H.2,H.1⟩
  · intro n _ m _ eq
    exact shift_injective b eq

theorem count_lower (b : ExteriorLabels) (K : ℕ) (hb : boundaryEven b) :
    (vacuumCutoff K).card ≤ (saturatedCutoff b (K+shiftCost b)).card := by
  apply Finset.card_le_card_of_injOn (shiftInto b)
  · intro n hn
    simp only [vacuumCutoff,mem_filter,mem_cutoff] at hn
    have H := vacuum_to_saturated_cutoff b n K hb hn.2 hn.1
    simp only [saturatedCutoff,mem_filter,mem_cutoff]
    exact ⟨H.2,H.1⟩
  · intro n _ m _ eq
    exact shift_injective b eq

theorem count_sandwich (b : ExteriorLabels) (K : ℕ) (hb : boundaryEven b) (hK : shiftCost b≤K) :
    (vacuumCutoff (K-shiftCost b)).card ≤ (saturatedCutoff b K).card ∧
    (saturatedCutoff b K).card ≤ (supportCutoff b K).card ∧
    (supportCutoff b K).card ≤ (vacuumCutoff (K+shiftCost b)).card := by
  exact ⟨by simpa only [Nat.sub_add_cancel hK] using count_lower b (K-shiftCost b) hb,
    card_le_card (subset_sat_support b K),count_upper b K⟩

theorem odd_boundary_support_empty (b : ExteriorLabels) (K : ℕ) (hb : ¬boundaryEven b) :
    supportCutoff b K=∅ := by
  ext n; simp only [supportCutoff,mem_filter,notMem_empty,iff_false]
  exact fun h=>hb (positive_boundary_even b n h.2)

#print axioms count_sandwich
#print axioms odd_boundary_support_empty
end
end LQG.SpinFoam.BulkParity
