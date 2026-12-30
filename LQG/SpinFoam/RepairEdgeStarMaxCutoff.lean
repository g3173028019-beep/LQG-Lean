import LQG.SpinFoam.RepairEdgeStarSeries

/-! The actual simultaneous colour cutoff in the ordinary 4→2 edge star.
The local vertex/tag-contraction estimates of manuscript 77 are precisely the
inputs of RepairEdgeStarSeries. The maximum cutoff is not a minimum cutoff:
partial shells at its boundary are kept separately. -/

namespace LQG.SpinFoam.RepairEdgeStarSeries
open Finset Filter
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {w : ℕ}

def keptTerm (contract : ℕ → Offsets w → E) (L n : ℕ) (o : Offsets w) : E := by
  classical
  exact if ∀ i : Fin 4, colors n o i ≤ L then amplitudeTerm contract n o else 0

def omittedTerm (contract : ℕ → Offsets w → E) (L n : ℕ) (o : Offsets w) : E := by
  classical
  exact if ∀ i : Fin 4, colors n o i ≤ L then 0 else amplitudeTerm contract n o

def keptShell (contract : ℕ → Offsets w → E) (L n : ℕ) : E :=
  ∑ o : Offsets w, keptTerm contract L n o

def omittedShell (contract : ℕ → Offsets w → E) (L n : ℕ) : E :=
  ∑ o : Offsets w, omittedTerm contract L n o

/-- Finite physical amplitude with every doubled spin at most L. The unique
minimum encoding in colors_cover and colors_injective means there is no
duplication or extra restriction on physical colour tuples. -/
def maxCutoff (contract : ℕ → Offsets w → E) (L : ℕ) : E :=
  ∑ n ∈ range (L+1), keptShell contract L n

lemma term_partition (contract : ℕ → Offsets w → E) (L n : ℕ) (o : Offsets w) :
    keptTerm contract L n o + omittedTerm contract L n o = amplitudeTerm contract n o := by
  classical
  unfold keptTerm omittedTerm
  split_ifs <;> simp

lemma shell_partition (contract : ℕ → Offsets w → E) (L n : ℕ) :
    keptShell contract L n + omittedShell contract L n = shell contract n := by
  unfold keptShell omittedShell shell
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun o _ => term_partition contract L n o)

lemma keptShell_zero (contract : ℕ → Offsets w → E) {L n : ℕ} (h : L < n) :
    keptShell contract L n = 0 := by
  classical
  unfold keptShell
  apply sum_eq_zero
  intro o _
  unfold keptTerm
  apply if_neg
  intro ha
  have hh := ha 0
  simp only [colors] at hh
  omega

lemma omittedShell_zero (contract : ℕ → Offsets w → E) {L n : ℕ}
    (h : n < L+1-w) : omittedShell contract L n = 0 := by
  classical
  unfold omittedShell
  apply sum_eq_zero
  intro o _
  unfold omittedTerm
  apply if_pos
  intro i
  have ho : (o i).val ≤ w := Nat.le_of_lt_succ (o i).isLt
  simp only [colors]
  omega

variable (contract : ℕ → Offsets w → E) (K : ℝ) (hK : 0 ≤ K)
  (h : ∀ n o, ‖amplitudeTerm contract n o‖ ≤ K/((n:ℝ)+1)^2)

include hK h in
lemma kept_bound (L n : ℕ) :
    ‖keptShell contract L n‖ ≤ ((Fintype.card (Offsets w):ℝ)*K) * (1/((n:ℝ)+1)^2) := by
  classical
  unfold keptShell
  calc
    ‖∑ o : Offsets w, keptTerm contract L n o‖ ≤
        ∑ o : Offsets w, ‖keptTerm contract L n o‖ := norm_sum_le _ _
    _ ≤ ∑ _o : Offsets w, K/((n:ℝ)+1)^2 := by
      apply sum_le_sum
      intro o _
      unfold keptTerm
      split_ifs
      · exact h n o
      · rw [norm_zero]
        positivity
    _ = _ := by simp [div_eq_mul_inv,mul_assoc]

include hK h in
lemma omitted_bound (L n : ℕ) :
    ‖omittedShell contract L n‖ ≤ ((Fintype.card (Offsets w):ℝ)*K) * (1/((n:ℝ)+1)^2) := by
  classical
  unfold omittedShell
  calc
    ‖∑ o : Offsets w, omittedTerm contract L n o‖ ≤
        ∑ o : Offsets w, ‖omittedTerm contract L n o‖ := norm_sum_le _ _
    _ ≤ ∑ _o : Offsets w, K/((n:ℝ)+1)^2 := by
      apply sum_le_sum
      intro o _
      unfold omittedTerm
      split_ifs
      · rw [norm_zero]
        positivity
      · exact h n o
    _ = _ := by simp [div_eq_mul_inv,mul_assoc]

include hK h in
lemma kept_summable (L : ℕ) : Summable (keptShell contract L) :=
  (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (kept_bound contract K hK h L)
    (invsq_summable.mul_left ((Fintype.card (Offsets w):ℝ)*K))).of_norm

include hK h in
lemma omitted_summable (L : ℕ) : Summable (omittedShell contract L) :=
  (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (omitted_bound contract K hK h L)
    (invsq_summable.mul_left ((Fintype.card (Offsets w):ℝ)*K))).of_norm

include hK h in
theorem actual_max_cutoff_error_eq (L : ℕ) :
    fullAmplitude contract - maxCutoff contract L = ∑' n, omittedShell contract L n := by
  have hk := kept_summable contract K hK h L
  have ho := omitted_summable contract K hK h L
  have hs : (∑' n, keptShell contract L n) = maxCutoff contract L := by
    unfold maxCutoff
    rw [← hk.sum_add_tsum_nat_add (L+1)]
    have hz : (fun n => keptShell contract L (n+(L+1))) = fun _ => 0 := by
      funext n
      apply keptShell_zero
      omega
    rw [hz, tsum_zero, add_zero]
  rw [full_eq_shell contract K hK h]
  have hm : (∑' n, shell contract n) =
      (∑' n, keptShell contract L n) + ∑' n, omittedShell contract L n := by
    rw [← hk.tsum_add ho]
    congr 1
    funext n
    exact (shell_partition contract L n).symm
  rw [hm, hs, add_sub_cancel_left]

include hK h in
/-- Norm error of the actual maximum over all four independently labelled
physical face spins. The width-dependent shift is the only cutoff correction. -/
theorem actual_max_cutoff_tail (L : ℕ) :
    ‖fullAmplitude contract - maxCutoff contract L‖ ≤
      ((Fintype.card (Offsets w):ℝ)*K) * (2/((↑(L+1-w):ℝ)+1)) := by
  rw [actual_max_cutoff_error_eq contract K hK h]
  have hz : (∑ n ∈ range (L+1-w), omittedShell contract L n) = 0 := by
    apply sum_eq_zero
    intro n hn
    exact omittedShell_zero contract (mem_range.mp hn)
  have hb := inverse_square_series_tail (omittedShell contract L)
    ((Fintype.card (Offsets w):ℝ)*K) (by positivity)
    (omitted_bound contract K hK h L) (L+1-w)
  rw [hz, sub_zero] at hb
  exact hb

/-- Manuscript-77 local d^{-3/2} vertex estimates yield the unprojected,
full physical maximum-cutoff O(L^{-1}) operator-norm tail. -/
theorem physical_edge_star_max_cutoff_tail
    (contract : ℕ → Offsets w → E)
    (v : ℕ → Offsets w → Fin 4 → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hV : ∀ n o i, 0 ≤ v n o i ∧ v n o i ≤ c/(((n:ℝ)+1)*Real.sqrt ((n:ℝ)+1)))
    (hC : ∀ n o, ‖contract n o‖ ≤ ∏ i : Fin 4, v n o i)
    (L : ℕ) :
    ‖fullAmplitude contract - maxCutoff contract L‖ ≤
      ((Fintype.card (Offsets w):ℝ)*(((w:ℝ)+1)^4*c^4)) *
        (2/((↑(L+1-w):ℝ)+1)) := by
  exact actual_max_cutoff_tail contract _ (by positivity)
    (coefficient_bound contract v c hc hV hC) L

#print axioms actual_max_cutoff_error_eq
#print axioms actual_max_cutoff_tail
#print axioms physical_edge_star_max_cutoff_tail
end
end LQG.SpinFoam.RepairEdgeStarSeries
