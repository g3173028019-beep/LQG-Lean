import LQG.Phenomenology.HybridMSOriginalHardyRepair

/-! Full infinite original source Hardy estimate and its application
to the actual parity inverse; no finite-volume truncation is retained. -/
namespace LQG.Phenomenology.HybridMSOriginalHardyLimitRepair
open HybridMSOriginalHardyRepair
open HybridMSOriginalParityInverseRepair (parityTail oddCharge physicalChi physicalInverse actual_inverse_chi)
open HybridMSOriginalEnergyRepair (grad chi grad_sq norm_sub_sq)
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 450000

noncomputable def fullTail (a : ℕ→ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ,if n≤k then a k else 0

lemma actual_partialTail_limit (a : ℕ→ℝ) (ha : Summable a) (hn : ∀ k,0≤a k) (n : ℕ) :
    Tendsto (fun N=>partialTail a N n) atTop (𝓝 (fullTail a n)) := by
  have hs : Summable (fun k : ℕ=>if n≤k then a k else 0) :=
    ha.of_nonneg_of_le (fun k=>by split; exact hn k; exact le_rfl) (fun k=>by split <;> simp [hn k])
  exact hs.hasSum.tendsto_sum_nat

/-- Exact infinite weighted tail estimate of the previous original
odd-domain proof, including every physical positive-lattice site. -/
theorem actual_infinite_Hardy (a : ℕ→ℝ) (ha : Summable a) (hn : ∀ k,0≤a k)
    (hweighted : Summable (fun k : ℕ=>((k:ℝ)+1)^3*(a k)^2)) :
    Summable (fun n : ℕ=>((n:ℝ)+1)*(fullTail a n)^2) ∧
    (∑' n : ℕ,((n:ℝ)+1)*(fullTail a n)^2)≤2*(∑' k : ℕ,((k:ℝ)+1)^3*(a k)^2) := by
  have hpartial : ∀ N : ℕ,(∑ n ∈ Finset.range N,((n:ℝ)+1)*(fullTail a n)^2)≤
    2*(∑' k : ℕ,((k:ℝ)+1)^3*(a k)^2) := by
    intro N
    have hlim : ∀ s : Finset ℕ,
        Tendsto (fun M : ℕ=>∑ n ∈ s,((n:ℝ)+1)*(partialTail a M n)^2) atTop
          (𝓝 (∑ n ∈ s,((n:ℝ)+1)*(fullTail a n)^2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert m s hm ih =>
        simp only [Finset.sum_insert hm]
        exact (((actual_partialTail_limit a ha hn m).pow 2).const_mul ((m:ℝ)+1)).add ih
    apply le_of_tendsto (hlim (Finset.range N))
    filter_upwards [eventually_ge_atTop N] with M hNM
    calc
      _ ≤ ∑ n ∈ Finset.range M,((n:ℝ)+1)*(partialTail a M n)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) (fun _ _ _=>by positivity)
      _ ≤ 2*∑ k ∈ Finset.range M,((k:ℝ)+1)^3*(a k)^2 :=
        actual_finite_Hardy a M
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hweighted.sum_le_tsum _ (fun _ _=>by positivity)) (by norm_num)
  exact ⟨summable_of_sum_range_le (fun _=>by positivity) hpartial,
    Real.tsum_le_of_sum_range_le (fun _=>by positivity) hpartial⟩

noncomputable def sourceDiff (d : ℕ→ℂ) (k : ℕ) : ℝ :=
  ‖d (k+2)-d (k+1)‖
lemma sourceDiff_summable (d : ℕ→ℂ) (hd : Summable (fun n=>‖d n‖)) :
    Summable (sourceDiff d) := by
  have h1 := (summable_nat_add_iff 1).mpr hd
  have h2 := (summable_nat_add_iff 2).mpr hd
  exact (h2.add h1).of_nonneg_of_le (fun _=>norm_nonneg _) (fun _=>norm_sub_le _ _)

/-- The actual one-bond inverse-gradient equals the paired
alternating tail, controlled by the full positive source-difference
tail starting at that same physical bond. -/
theorem actual_parity_neighbor_bound (d : ℕ→ℂ) (hd : Summable (fun n=>‖d n‖))
    (hds : Summable d) (n : ℕ) :
    ‖parityTail d (n+1)-parityTail d n‖≤fullTail (sourceDiff d) n := by
  have hinj : ∀ j : ℕ,Function.Injective (fun k : ℕ=>j+1+2*k) := by
    intro j a b h; dsimp at h; omega
  have hs0 := hds.comp_injective (hinj n)
  have hs1 := hds.comp_injective (hinj (n+1))
  have hdiff : Summable (fun k : ℕ=>‖d (n+1+2*k)-d (n+1+1+2*k)‖) :=
    ((hd.comp_injective (hinj n)).add (hd.comp_injective (hinj (n+1)))).of_nonneg_of_le
        (fun _=>norm_nonneg _) (fun _=>norm_sub_le _ _)
  have hs0' : Summable (fun k : ℕ=>d (n+1+2*k)) := hs0
  have hs1' : Summable (fun k : ℕ=>d (n+1+1+2*k)) := hs1
  have hss : (∑' k : ℕ,(d (n+1+2*k)-d (n+1+1+2*k)))=
      (∑' k : ℕ,d (n+1+2*k))-(∑' k : ℕ,d (n+1+1+2*k)) := hs0'.tsum_sub hs1'
  rw [parityTail,parityTail,neg_sub_neg,←hss]
  calc
    _ ≤ ∑' k : ℕ,‖d (n+1+2*k)-d (n+1+1+2*k)‖ :=
      norm_tsum_le_tsum_norm hdiff
    _ ≤ _ := by
      unfold fullTail
      have hsa := sourceDiff_summable d hd
      have hs : Summable (fun k : ℕ=>if n≤k then sourceDiff d k else 0) :=
        hsa.of_nonneg_of_le (fun k=>by split; exact norm_nonneg _; exact le_rfl)
          (fun k=>by split <;> simp [sourceDiff])
      apply hdiff.tsum_le_tsum_of_inj (fun k : ℕ=>n+2*k)
        (by intro a b h; dsimp at h; omega)
        (fun k _=>by split; exact norm_nonneg _; exact le_rfl) _ hs
      intro k
      simp only [if_pos (by omega : n≤n+2*k),sourceDiff]
      rw [norm_sub_rev,show n+1+2*k=n+2*k+1 by omega,
        show n+1+1+2*k=n+2*k+2 by omega]

lemma actual_compatible_tail (d : ℕ→ℂ) (hcompat : oddCharge d=0) (n : ℕ) :
    physicalChi d n=parityTail d n := by
  by_cases h:n=0
  · subst n
    rw [physicalChi,if_pos rfl,HybridMSOriginalParityInverseRepair.formal_endpoint,hcompat,neg_zero]
  · exact if_neg h

/-- The true original physical Q energy of the actual parity inverse
is controlled by the source weighted difference; this is the
stability estimate used in its prior dense-domain construction. -/
theorem actual_parity_inverse_energy (c : ℝ) (hc : 0≤c) (d : ℕ→ℂ)
    (hd : Summable (fun n=>‖d n‖)) (hds : Summable d) (hcompat : oddCharge d=0)
    (hweighted : Summable (fun k : ℕ=>((k:ℝ)+1)^3*(sourceDiff d k)^2)) :
    Summable (fun n=>‖grad c (physicalInverse d) n‖^2) ∧
      (∑' n,‖grad c (physicalInverse d) n‖^2)≤
         2*c*(∑' n : ℕ,((n:ℝ)+1)^3*(sourceDiff d n)^2) := by
  have hH := actual_infinite_Hardy (sourceDiff d) (sourceDiff_summable d hd)
    (fun _=>norm_nonneg _) hweighted
  have hdom : ∀ n : ℕ,‖grad c (physicalInverse d) n‖^2≤
      c*(((n:ℝ)+1)*(fullTail (sourceDiff d) n)^2) := by
    intro n
    rw [grad_sq c _ _ hc,actual_inverse_chi,actual_inverse_chi,actual_compatible_tail d hcompat,
      actual_compatible_tail d hcompat]
    have ht := actual_parity_neighbor_bound d hd hds n
    have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
    calc
      _ ≤ c*((n:ℝ)+1/2)*(fullTail (sourceDiff d) n)^2 :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ _ := by
        rw [←mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ hc
        linarith
  have hsum := (hH.1.mul_left c).of_nonneg_of_le (fun n=>sq_nonneg _) hdom
  refine ⟨hsum,?_⟩
  calc
    _ ≤ ∑' n : ℕ,c*(((n:ℝ)+1)*(fullTail (sourceDiff d) n)^2) :=
      hsum.tsum_le_tsum hdom (hH.1.mul_left c)
    _ ≤ _ := by
      rw [tsum_mul_left]
      calc
        _ ≤ c*(2*(∑' n : ℕ,((n:ℝ)+1)^3*(sourceDiff d n)^2)) := mul_le_mul_of_nonneg_left hH.2 hc
        _ = _ := by ring

#print axioms actual_infinite_Hardy
#print axioms actual_parity_neighbor_bound
#print axioms actual_parity_inverse_energy
end LQG.Phenomenology.HybridMSOriginalHardyLimitRepair
