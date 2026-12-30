import LQG.Continuum.Transfer
import LQG.Continuum.Response
import LQG.Continuum.Fugacity
/-! Canonical spin-occupation transfer for Han's *actual*, finite,
zero-boost stack. Three type-k strands have the same Casimir cost as
k(k+2) spin-half strands. Conditioning and then deleting that packet yields
an exact ratio and a uniform-in-cutoff geometric tail. -/
noncomputable section
open scoped BigOperators
open LQG.Continuum.HanFace
namespace LQG.Continuum.Transfer

def block {D : ℕ} (i : Fin D) (n : ℕ) : Raw D := fun j => if j=i then n else 0

theorem block_cost {D : ℕ} (i : Fin D) (r : ℕ) : cost (block i r)=r*cas (i.val+1) := by
  unfold cost
  rw [Finset.sum_eq_single i] <;> simp_all [block]

theorem block_weight {D : ℕ} (l : ℝ) (i : Fin D) (r : ℕ) :
    wt l (block i r)=(l*((i.val:ℝ)+2)^2)^r := by
  unfold wt
  rw [Finset.prod_eq_single i] <;> simp_all [block]

theorem event_above_cap {A : ℕ} (l : ℝ) (d : Raw A) (h : A<cost d) :
    event l d=0 := by
  unfold event
  apply Finset.sum_eq_zero
  intro n hn
  obtain ⟨hs,hlo⟩ := Finset.mem_filter.mp hn
  have h1 := (Finset.mem_filter.mp hs).2.2
  have h2 : cost d ≤ energy n := Finset.sum_le_sum
    (fun i _ => Nat.mul_le_mul_right (cas (i.val+1)) (hlo i))
  omega

theorem uncapped_balance {A : ℕ} (l : ℝ) (s t : Raw A)
    (h : 0<cost s) (he : cost s=cost t) :
    wt l t * event l s = wt l s * event l t := by
  by_cases ha : cost s ≤ A
  · exact balanced_transfer l s t h ha he
  · rw [event_above_cap _ _ (by omega), event_above_cap _ _ (by omega),mul_zero,mul_zero]

def tail {A : ℕ} (l : ℝ) (i : Fin A) (q : ℕ) : ℝ :=
    event l (block i q) / (face l A).eval 1

theorem tail_event {A : ℕ} (l : ℝ) (i : Fin A) (q : ℕ) :
    event l (block i q)=∑ n ∈ (states A).filter (fun n => q≤(n i).val), weight l n := by
  unfold event
  congr 1
  ext n
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hs,h⟩; exact ⟨hs,by simpa [block] using h i⟩
  · rintro ⟨hs,h⟩; refine ⟨hs,?_⟩; intro j
    by_cases hj : j=i <;> simp_all [block]

theorem tail_le_one {A : ℕ} (hA : 3≤A) {l : ℝ} (hl : 0<l) (i:Fin A) (q:ℕ) :
    tail l i q ≤ 1 := by
  apply (div_le_one (positive_partition hl hA)).mpr
  rw [event,cutoff_partition]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    (fun n _ _ => (positive_weight hl n).le)

/-- Exact balance, including the case that both occupation events are empty.
The factor is exp(3E(gain_k-gain_1))^r. -/
theorem triple_transport {A:ℕ} (hA:3≤A) {l:ℝ} (hl:0<l) (i:Fin A) (r:ℕ) (hr:0<r) :
    tail l i (3*r) =
      ((l*((i.val:ℝ)+2)^2)^3/(4*l)^(cas (i.val+1)))^r *
      tail l (⟨0,by omega⟩ : Fin A) (cas (i.val+1)*r) := by
  let z : Fin A := ⟨0,by omega⟩
  let E := cas (i.val+1)
  have hE : 0<E := by dsimp [E,cas]; exact Nat.mul_pos (by omega) (by omega)
  have hs : cost (block i (3*r)) = cost (block z (E*r)) := by
    simp [block_cost,z,cas,E]; ring
  have h := uncapped_balance l (block i (3*r)) (block z (E*r))
    (by rw [block_cost]; exact Nat.mul_pos (by omega) hE) hs
  rw [block_weight,block_weight] at h
  have he : ((4*l)^E)^r * event l (block i (3*r)) =
      ((l*((i.val:ℝ)+2)^2)^3)^r * event l (block z (E*r)) := by
    norm_num [z,pow_mul] at h ⊢
    simpa [mul_comm l 4] using h
  unfold tail
  change event l (block i (3*r)) / (face l A).eval 1 = ((l*((i.val:ℝ)+2)^2)^3/(4*l)^E)^r * (event l (block z (E*r)) / (face l A).eval 1)
  rw [← mul_div_assoc]
  congr 1
  rw [div_pow,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  simpa [mul_comm] using he

/-- No normalization factor depending on the cutoff enters the bound. -/
theorem geometric_tail {A:ℕ} (hA:3≤A) {l:ℝ} (hl:0<l) (i:Fin A) (r:ℕ) (hr:0<r) :
    tail l i (3*r) ≤ ((l*((i.val:ℝ)+2)^2)^3/(4*l)^(cas (i.val+1)))^r := by
  rw [triple_transport hA hl i r hr]
  have h := tail_le_one hA hl (⟨0,by omega⟩ : Fin A) (cas (i.val+1)*r)
  exact mul_le_of_le_one_right (by positivity) h

theorem geometric_ratio_lt_one {l:ℝ} (hl:0<l) (k:ℕ) (hk:0<k) :
    (l*((k:ℝ)+1)^2)^3/(4*l)^cas k < 1 ↔ Fugacity.gain l k < Fugacity.gain l 1 := by
  have he : 0<(cas k:ℝ) := by unfold cas; positivity
  have heq : (cas k:ℝ) = ((k:ℝ)+1)^2-1 := by simp [cas];ring
  have h1 : Fugacity.gain l 1 = Real.log (4*l)/3 := by norm_num [Fugacity.gain,mul_comm]
  rw [div_lt_one (by positivity), ← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,h1]
  unfold Fugacity.gain
  rw [← heq,div_lt_div_iff₀ he (by norm_num)]
  push_cast
  constructor <;> intro h <;> linarith

#print axioms triple_transport
#print axioms geometric_tail
#print axioms geometric_ratio_lt_one
end LQG.Continuum.Transfer
