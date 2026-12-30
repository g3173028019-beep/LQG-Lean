import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact local physical allocation for the Freudenthal 4-simplex open
Frobenius bound (Foss v5 Proposition 5 (9)). Triangles are indexed by their
two omitted vertices in the ordered five-vertex simplex; type six iff
the omitted vertices are cyclically consecutive. No extra face weight. -/
namespace LQG.SpinFoam.RepairNativeFaceAllocation
open Finset
noncomputable section

abbrev Face := {q : Fin 5 × Fin 5 // q.1 < q.2}
def six (f : Face) : Bool :=
  decide (f.1.2.val = f.1.1.val+1 ∨ (f.1.1.val=0 ∧ f.1.2.val=4))
def faces (t : Fin 5) : Finset Face :=
  univ.filter fun f => f.1.1=t ∨ f.1.2=t

def costQ (f : Face) : ℚ := if six f then 11/100 else 3/200
def cost (f : Face) : ℝ := (costQ f : ℝ)
def beta (s : Bool) : ℝ := if s then 19/50 else 57/100

theorem face_card : Fintype.card Face = 10 := by decide +kernel
theorem tetra_card (t : Fin 5) : (faces t).card=4 := by
  fin_cases t <;> decide +kernel
theorem two_tets (f : Face) : (univ.filter fun t : Fin 5 => f ∈ faces t).card=2 := by
  have hh : ∀ f : Face, (univ.filter fun t : Fin 5 => f ∈ faces t).card=2 := by
    decide +kernel
  exact hh f
theorem costQ_sum (t : Fin 5) : ∑ f ∈ faces t, costQ f = 1/4 := by
  fin_cases t <;> decide +kernel
theorem cost_sum (t : Fin 5) : ∑ f ∈ faces t, cost f = 1/4 := by
  unfold cost
  rw [← Rat.cast_sum, costQ_sum]
  norm_num
theorem cost_nonneg (f : Face) : 0 ≤ cost f := by
  unfold cost costQ
  split_ifs <;> norm_num
theorem beta_relation (f : Face) : (3:ℝ)/5-2*cost f=beta (six f) := by
  unfold cost costQ beta
  cases six f <;> norm_num

private theorem rpow_prod_sum {α : Type*} (s : Finset α) {d : ℝ}
    (hd : 0<d) (c : α→ℝ) : d^(∑ i ∈ s,c i)=∏ i ∈ s,d^(c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, Real.rpow_add hd, ih]

/-- The actual tetra min is the infimum of its four physical dimensions. -/
def minimum (d : Face→ℝ) (t : Fin 5) : ℝ :=
  (faces t).inf' (by
    have hc := tetra_card t
    exact Finset.card_pos.mp (by omega)) d

theorem minimum_ge_one (d : Face→ℝ) (hd : ∀ f,1≤d f) (t : Fin 5) :
    1≤minimum d t := by
  unfold minimum
  exact Finset.le_inf' _ _ (fun f _ => hd f)

theorem minimum_le (d : Face→ℝ) {t : Fin 5} {f : Face} (hf : f ∈ faces t) :
    minimum d t ≤ d f := Finset.inf'_le _ hf

/-- Two physical occurrences of every triangle, each receiving its assigned
cost. This includes the wraparound gaps and every one of the five tetrahedra. -/
theorem allocate_one (d : Face→ℝ) (hd : ∀ f,1≤d f) (t : Fin 5) :
    minimum d t ^ ((1:ℝ)/4) ≤ ∏ f ∈ faces t, d f ^ cost f := by
  rw [← cost_sum t, rpow_prod_sum _ (lt_of_lt_of_le zero_lt_one (minimum_ge_one d hd t))]
  apply prod_le_prod₀
  · intro f hf
    exact Real.rpow_nonneg (le_trans zero_le_one (minimum_ge_one d hd t)) _
  · intro f hf
    exact Real.rpow_le_rpow (le_trans zero_le_one (minimum_ge_one d hd t)) (minimum_le d hf) (cost_nonneg f)

theorem all_tet_cost (d : Face→ℝ) (hd : ∀ f,1≤d f) :
    (∏ t : Fin 5, minimum d t ^ ((1:ℝ)/4)) ≤ ∏ f : Face, d f ^ (2*cost f) := by
  classical
  have hp := prod_le_prod₀ (s:=(univ : Finset (Fin 5)))
    (fun t _ => Real.rpow_nonneg (le_trans zero_le_one (minimum_ge_one d hd t)) _)
    (fun t _ => allocate_one d hd t)
  apply hp.trans_eq
  simp_rw [faces, prod_filter]
  rw [prod_comm]
  apply prod_congr rfl
  intro f _
  have hcard : (univ.filter fun a : Fin 5 => f.1.1=a ∨ f.1.2=a).card=2 := by
    simpa [faces] using two_tets f
  rw [← prod_filter, prod_const, hcard]
  rw [pow_two, ← Real.rpow_add (lt_of_lt_of_le zero_lt_one (hd f))]
  congr 1
  ring

/-- Recover the balanced true link exponents from the original minimum
factor of the local Frobenius estimate, not an additional hypothesis. -/
theorem allocate_foss_bound (d : Face→ℝ) (hd : ∀ f,1≤d f) :
    (∏ t : Fin 5, minimum d t ^ ((1:ℝ)/4)) *
      (∏ f : Face,d f ^ (-(3:ℝ)/5))
      ≤ ∏ f : Face,d f ^ (-beta (six f)) := by
  apply (mul_le_mul_of_nonneg_right (all_tet_cost d hd)
    (prod_nonneg fun f _ => Real.rpow_nonneg (le_trans zero_le_one (hd f)) _)).trans_eq
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro f _
  rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one (hd f)), ← beta_relation]
  congr 1
  ring

#print axioms allocate_one
#print axioms all_tet_cost
#print axioms allocate_foss_bound
end
end LQG.SpinFoam.RepairNativeFaceAllocation
