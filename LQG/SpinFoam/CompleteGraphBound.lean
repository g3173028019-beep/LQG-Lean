import LQG.SpinFoam.SimplexKernel
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Finite simple graph estimate for the remaining Haar problem. On K5 every
edge occurs twice among five spanning stars. AM–GM turns the ten-edge product
into an average of factorizable rooted trees with exponent 5/2 (> hyperbolic
volume-growth threshold 2). No independence of different edges is assumed. -/
namespace LQG.SpinFoam
open Finset
open scoped BigOperators
noncomputable section
def incident (i : Tet) (f : Face) : Prop := i = f.val.1 ∨ i = f.val.2
instance (i : Tet) (f : Face) : Decidable (incident i f) :=
  inferInstanceAs (Decidable (i = f.val.1 ∨ i = f.val.2))

def starPower (w : Face → ℝ) (i : Tet) : ℝ :=
  ∏ f : Face, if incident i f then (w f)^((5:ℝ)/2) else 1

private theorem bothEnds (f : Face) : univ.filter (fun i => incident i f) = {f.val.1, f.val.2} := by
  apply Finset.ext
  intro i
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,incident,Finset.mem_insert,Finset.mem_singleton]

private theorem rootProduct (f : Face) (w : Face → ℝ) (hw : ∀ f, 0 ≤ w f) :
    (∏ i : Tet, if incident i f then (w f)^((1:ℝ)/2) else 1) = w f := by
  calc
    _ = (w f ^ ((1:ℝ)/2))^2 := by rw [prod_ite]; simp [bothEnds,f.property.ne]
    _ = _ := by rw [← Real.sqrt_eq_rpow,Real.sq_sqrt (hw f)]

private theorem star_nonneg (w : Face → ℝ) (hw : ∀ f, 0 ≤ w f) (i : Tet) :
    0 ≤ starPower w i := by
  apply prod_nonneg
  intro f _
  split
  · exact Real.rpow_nonneg (hw _) _
  · exact zero_le_one

private theorem powerProd (s : Finset Face) (f : Face → ℝ) (hf : ∀ i, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i)^p = ∏ i ∈ s, (f i)^p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,Real.mul_rpow (hf a) (prod_nonneg (fun i _ => hf i)),ih]

private theorem starRoot (w : Face → ℝ) (hw : ∀ f, 0 ≤ w f) (i : Tet) :
    (starPower w i)^((1:ℝ)/5) =
      ∏ f : Face, if incident i f then (w f)^((1:ℝ)/2) else 1 := by
  unfold starPower
  rw [powerProd]
  · apply prod_congr rfl
    intro f _
    by_cases hi : incident i f
    · simp only [hi,ite_true,← Real.rpow_mul (hw f)]
      norm_num
    · simp [hi]
  · intro f
    split
    · exact Real.rpow_nonneg (hw _) _
    · exact zero_le_one

theorem tenEdge_le_fiveStars (w : Face → ℝ) (hw : ∀ f, 0 ≤ w f) :
    ∏ f, w f ≤ ∑ i : Tet, (1/5:ℝ) * starPower w i := by
  have hs : ∑ _i : Tet, (1/5:ℝ) = 1 := by norm_num [Tet]
  have H := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Tet => (1/5:ℝ))
    (starPower w) (by intros; positivity) hs (fun i _ => star_nonneg w hw i)
  simp_rw [starRoot w hw] at H
  rw [prod_comm] at H
  simpa only [rootProduct _ w hw] using H

#print axioms tenEdge_le_fiveStars
end
end LQG.SpinFoam
