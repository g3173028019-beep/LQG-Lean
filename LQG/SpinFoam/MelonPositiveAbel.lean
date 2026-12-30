import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! A positive weighted spin sum has the same finite or infinite limit
under Abel removal and monotone enlargement of all finite cutoffs.
It cannot be made finite by oscillatory rearrangement of its spin
labels. Keeping the limit in ENNReal avoids falsely identifying the
ordinary Bochner value of an unsummable real series with its limit. -/
namespace LQG.SpinFoam.BulkCounting
open Set Filter Finset
open scoped Topology ENNReal
noncomputable section
variable {I : Type*} (a : I→ℝ) (p : I→ℕ)

def positiveAbel (q : ℝ) : ℝ≥0∞ := ∑' i : I, ENNReal.ofReal (a i * q^p i)

theorem positive_abel_mono (ha : ∀i,0≤a i) {q r : ℝ} (hq : 0≤q) (hqr : q≤r) :
    positiveAbel a p q ≤ positiveAbel a p r := by
  apply ENNReal.tsum_le_tsum
  intro i
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqr _) (ha i))

theorem positive_abel_limit (ha : ∀i,0≤a i) :
    Tendsto (positiveAbel a p) (𝓝[Set.Ico 0 1] 1)
      (𝓝 (∑' i, ENNReal.ofReal (a i))) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    rw [ENNReal.tsum_eq_iSup_sum] at hb
    obtain ⟨S,hS⟩ := lt_iSup_iff.mp hb
    have cont : Continuous (fun q : ℝ => ∑i ∈ S, a i * q^p i) := by fun_prop
    have hs : ∑ i ∈ S, ENNReal.ofReal (a i) =
        ENNReal.ofReal (∑i ∈ S, a i) :=
      (ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i)).symm
    have T : Tendsto (fun q : ℝ => ENNReal.ofReal (∑i ∈ S, a i * q^p i))
        (𝓝[Set.Ico 0 1] 1) (𝓝 (∑i ∈ S, ENNReal.ofReal (a i))) := by
      rw [hs]
      simpa using ENNReal.tendsto_ofReal (cont.continuousAt.continuousWithinAt (s:=Set.Ico 0 1) (x:=1))
    have L := (tendsto_order.1 T).1 b hS
    filter_upwards [L,self_mem_nhdsWithin] with q hq hqmem
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (ha i) (pow_nonneg hqmem.1 _))] at hq
    exact hq.trans_le (ENNReal.sum_le_tsum S)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (show positiveAbel a p q ≤ ∑' i, ENNReal.ofReal (a i) from by
      simpa [positiveAbel] using positive_abel_mono a p ha hq.1 hq.2.le).trans_lt hb

#print axioms positive_abel_mono
#print axioms positive_abel_limit
end
end LQG.SpinFoam.BulkCounting
