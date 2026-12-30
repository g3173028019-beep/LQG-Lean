import LQG.Phenomenology.HybridMSOriginalParityLimitRepair
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The actual Hardy tail estimate used in the source stability proof
of hybrid-gauge-invariant-odd-dense-domain.md §3. Positive physical
sites k=n+1 are retained, including their exact counting weight. -/
namespace LQG.Phenomenology.HybridMSOriginalHardyRepair
open scoped BigOperators Topology
open Filter
set_option maxHeartbeats 400000

noncomputable def partialTail (a : ℕ→ℝ) (N n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N,if n≤k then a k else 0
noncomputable def invSq (n : ℕ) : ℝ := (1/((n:ℝ)+1))^2

lemma invSq_le (k : ℕ) :
    invSq k ≤ 2*(1/((k:ℝ)+1)-1/((k:ℝ)+2)) := by
  unfold invSq
  have h1 : 0<(k:ℝ)+1 := by positivity
  have h2 : 0<(k:ℝ)+2 := by positivity
  field_simp [h1.ne',h2.ne']
  nlinarith [show 0≤(k:ℝ) by positivity]

lemma invSq_partial (n N : ℕ) :
    partialTail invSq N n ≤
      2*(1/((n:ℝ)+1)-1/(((max n N:ℕ):ℝ)+1)) := by
  induction N with
  | zero => simp [partialTail]
  | succ N ih =>
    by_cases h : n≤N
    · rw [partialTail,Finset.sum_range_succ,if_pos h,max_eq_right (by omega : n≤N+1)]
      have ih' := ih
      rw [max_eq_right h] at ih'
      unfold partialTail at ih'
      have ht := invSq_le N
      push_cast
      rw [show (N:ℝ)+1+1=(N:ℝ)+2 by ring]
      linarith
    · have hn : N+1≤n := by omega
      rw [max_eq_left hn,sub_self,mul_zero,partialTail]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp [show ¬n≤k by omega]

lemma invSq_partial_simple (n N : ℕ) :
    partialTail invSq N n ≤ 2/((n:ℝ)+1) := by
  have h := invSq_partial n N
  have hp : 0≤1/(((max n N:ℕ):ℝ)+1) := by positivity
  rw [show (2:ℝ)/((n:ℝ)+1)=2*(1/((n:ℝ)+1)) by ring]
  linarith

/-- Weighted Cauchy-Schwarz on the actual tail, with the inverse-square
sum paid by an exact telescoping neighboring-site difference. -/
theorem actual_finite_tail_pointwise (a : ℕ→ℝ) (N n : ℕ) :
    ((n:ℝ)+1)*(partialTail a N n)^2 ≤
       2*partialTail (fun k=>((k:ℝ)+1)^2*(a k)^2) N n := by
  let f : ℕ→ℝ := fun k=>if n≤k then 1/((k:ℝ)+1) else 0
  let g : ℕ→ℝ := fun k=>if n≤k then ((k:ℝ)+1)*a k else 0
  have hs1 : (∑ k ∈ Finset.range N,f k*g k)=partialTail a N n := by
    unfold partialTail
    apply Finset.sum_congr rfl
    intro k _
    by_cases h:n≤k
    · simp only [f,g,if_pos h]
      field_simp
    · simp [f,g,h]
  have hs2 : (∑ k ∈ Finset.range N,(f k)^2)=partialTail invSq N n := by
    unfold partialTail
    apply Finset.sum_congr rfl
    intro k _
    by_cases h:n≤k <;> simp [f,h,invSq]
  have hs3 : (∑ k ∈ Finset.range N,(g k)^2)=
      partialTail (fun k=>((k:ℝ)+1)^2*(a k)^2) N n := by
    unfold partialTail
    apply Finset.sum_congr rfl
    intro k _
    by_cases h:n≤k <;> simp [g,h,mul_pow]
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) f g
  rw [hs1,hs2,hs3] at hC
  have ht := invSq_partial_simple n N
  have hp : 0≤partialTail (fun k=>((k:ℝ)+1)^2*(a k)^2) N n := by
    unfold partialTail
    apply Finset.sum_nonneg
    intro k _
    split <;> positivity
  have hn : 0<(n:ℝ)+1 := by positivity
  calc
    _ ≤ ((n:ℝ)+1) * (partialTail invSq N n *
        partialTail (fun k=>((k:ℝ)+1)^2*(a k)^2) N n) :=
      mul_le_mul_of_nonneg_left hC hn.le
    _ ≤ ((n:ℝ)+1) * ((2/((n:ℝ)+1)) *
        partialTail (fun k=>((k:ℝ)+1)^2*(a k)^2) N n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hp) hn.le
    _ = _ := by field_simp

lemma actual_tail_count (q : ℕ→ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N,partialTail q N n)=
      ∑ k ∈ Finset.range N,((k:ℝ)+1)*q k := by
  unfold partialTail
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_filter]
  have hset : (Finset.range N).filter (fun n=>n≤k)=Finset.range (k+1) := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_range]
    have hk' := Finset.mem_range.mp hk
    omega
  rw [hset,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  ring

/-- Exact finite Hardy inequality on the original positive sites. -/
theorem actual_finite_Hardy (a : ℕ→ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N,((n:ℝ)+1)*(partialTail a N n)^2) ≤
      2*∑ k ∈ Finset.range N,((k:ℝ)+1)^3*(a k)^2 := by
  calc
    _ ≤ ∑ n ∈ Finset.range N,2*partialTail (fun k=>((k:ℝ)+1)^2*(a k)^2) N n :=
      Finset.sum_le_sum (fun n _=>actual_finite_tail_pointwise a N n)
    _ = _ := by
      rw [← Finset.mul_sum,actual_tail_count]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring

#print axioms invSq_partial
#print axioms actual_finite_tail_pointwise
#print axioms actual_tail_count
#print axioms actual_finite_Hardy
end LQG.Phenomenology.HybridMSOriginalHardyRepair
