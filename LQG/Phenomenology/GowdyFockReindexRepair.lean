import Mathlib.Topology.Algebra.InfiniteSum.Real
open Set
namespace LQG.Phenomenology.GowdyOriginalFockRepair
/-- Infinite occupation reindexing with zero complement, used for the
actual number and creation rows below. -/
theorem reindex_zero_complement {I J : Type*} (p : J → Prop)
    (e : I ≃ {q : J // p q}) (v : J → ℝ)
    (hzero : ∀ q, ¬p q → v q = 0) :
    Summable v ↔ Summable (fun i : I => v (e i).1) := by
  classical
  have he : Set.indicator {q : J | p q} v = v := by
    funext q
    by_cases h : p q
    · simp [Set.indicator, h]
    · simp [Set.indicator, h, hzero q h]
  have hsub : Summable (v ∘ (Subtype.val : {q : J // p q} → J)) ↔ Summable v := by
    calc
      Summable (v ∘ (Subtype.val : {q : J // p q} → J)) ↔
          Summable (Set.indicator {q : J | p q} v) :=
        summable_subtype_iff_indicator (s := {q : J | p q}) (f := v)
      _ ↔ Summable v := by rw [he]
  have hEquiv := (e.summable_iff (f := fun q : {q : J // p q} => v q.1)).symm
  exact hsub.symm.trans hEquiv

theorem reindex_zero_complement_tsum {I J : Type*} (p : J → Prop)
    (e : I ≃ {q : J // p q}) (v : J → ℝ)
    (hzero : ∀ q, ¬p q → v q = 0) :
    (∑' i : I, v (e i).1) = ∑' q : J, v q := by
  classical
  have hsupport : Function.support v ⊆ {q : J | p q} := by
    intro q hq
    by_contra hn
    exact hq (hzero q hn)
  have hEq : (∑' i : I, v (e i).1) = ∑' q : {q : J // p q}, v q.1 :=
    e.tsum_eq (fun q : {q : J // p q} => v q.1)
  exact hEq.trans (tsum_subtype_eq_of_support_subset (f := v) hsupport)


#print axioms reindex_zero_complement
#print axioms reindex_zero_complement_tsum
end LQG.Phenomenology.GowdyOriginalFockRepair
