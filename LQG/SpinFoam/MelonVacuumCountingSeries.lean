import LQG.SpinFoam.MelonVacuumInfiniteChart
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! Exact Abel generating function of the kinematically allowed
vacuum-exterior six-spin assignments, **without** EPRL dynamical
weights. The rank-one support was exhaustively described by the
checked integer chart. Here the resulting independent geometric
series are summed. Equal cutoff growth of this counting measure
must not be mistaken for the divergence degree of the true graph. -/
namespace LQG.SpinFoam.BulkParity
open ENNReal
open scoped ENNReal
noncomputable section

abbrev AllowedVacuum := {n : Labels // sewnRank vacuumBoundary n = 1}

def vacuumEquiv : CutChart ≃ AllowedVacuum where
  toFun t := ⟨labelFromChart t,chart_rank_one t⟩
  invFun n := chartFromLabel n.val
  left_inv := label_read
  right_inv n := Subtype.ext (label_write n.val n.property)

def singletonEquiv : SingletonWeights ≃ ℕ×ℕ×ℕ×ℕ where
  toFun a := (a.a0,a.a1,a.a2,a.a3)
  invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩
  left_inv a := by cases a;rfl
  right_inv p := by obtain ⟨a,b,c,d⟩ := p;rfl

def countingSeries (q : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : AllowedVacuum, q^(totalLabel n.val)

lemma single_geometric (q : ℝ≥0∞) :
    (∑' a : SingletonWeights, q^(3*singleTotal a)) = ((1-q^3)⁻¹)^4 := by
  rw [←singletonEquiv.symm.tsum_eq]
  change (∑' p : ℕ×ℕ×ℕ×ℕ, q^(3*(p.1+p.2.1+p.2.2.1+p.2.2.2)))=_
  simp only [mul_add,pow_add,pow_mul,ENNReal.tsum_prod,ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right,ENNReal.tsum_geometric]
  rw [pow_succ,pow_succ,pow_succ,pow_one]
  ac_rfl

lemma pair_geometric (q : ℝ≥0∞) :
    (∑' p : PairChart, q^(4*pairTotal (pairsFromChart p))) =
      1+3*q^4*((1-q^4)⁻¹)^2 := by
  let E := Equiv.optionEquivSumPUnit (Fin 3 × ℕ × ℕ)
  let f (s : (Fin 3×ℕ×ℕ) ⊕ PUnit) : ℝ≥0∞ :=
    q^(4*pairTotal (pairsFromChart (E.symm s)))
  have H : (∑'p : PairChart, q^(4*pairTotal (pairsFromChart p))) = ∑' s,f s :=
    E.symm.tsum_eq (fun p => q^(4*pairTotal (pairsFromChart p))) |>.symm
  rw [H]
  have sumsplit : (∑'s,f s) = (∑' t : Fin 3×ℕ×ℕ,f (Sum.inl t))+(∑'u:PUnit,f (Sum.inr u)) :=
    Summable.tsum_sum (f:=f) ENNReal.summable ENNReal.summable
  rw [sumsplit]
  have apex : (∑'u:PUnit,f (Sum.inr u))=1 := by simp [f,E,pairsFromChart,pairTotal]
  have body (t : Fin 3×ℕ×ℕ) : f (Sum.inl t)=q^(4*(t.2.1+t.2.2+1)) := by
    change q^(4*pairTotal (pairsFromChart (some (t.1,t.2.1,t.2.2))))=_
    rw [chart_weight]
  rw [apex]
  simp_rw [body]
  simp only [mul_add,pow_add,pow_mul,pow_one,ENNReal.tsum_prod,ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right,ENNReal.tsum_geometric]
  rw [tsum_fintype,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,pow_two]
  ac_rfl

theorem vacuum_counting_resolvent (q : ℝ≥0∞) :
    countingSeries q = ((1-q^3)⁻¹)^4 * (1+3*q^4*((1-q^4)⁻¹)^2) := by
  rw [countingSeries,←vacuumEquiv.tsum_eq]
  change (∑'t:CutChart,q^(totalLabel (labelFromChart t)))=_
  have E (t : CutChart) :
      q^(totalLabel (labelFromChart t))=
        q^(3*singleTotal t.1)*q^(4*pairTotal (pairsFromChart t.2)) := by
    unfold labelFromChart
    rw [shell_grade,pow_add];rfl
  simp_rw [E]
  rw [ENNReal.tsum_prod]
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right,single_geometric,pair_geometric]

#print axioms vacuum_counting_resolvent
end
end LQG.SpinFoam.BulkParity
