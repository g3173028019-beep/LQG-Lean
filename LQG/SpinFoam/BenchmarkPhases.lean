import LQG.SpinFoam.BenchmarkGeometry
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Exact frequencies for the 5:2 simplex. Orientation convention selects the
saddle with four positive base-side logarithms and six negative side-side
logarithms; the opposite choice reverses both signs. No numerical convergence
or Hessian remainder is inferred (Martinon 2612.32464 Eqs. 8.3, 8.5–8.6). -/
namespace LQG.SpinFoam.Benchmark
open Finset
open scoped BigOperators
noncomputable section

def baseClass (f : Face) : Prop := f.val.1 = 0
instance : DecidablePred baseClass := fun f => inferInstanceAs (Decidable (f.val.1 = 0))
theorem counts : (univ.filter baseClass).card = 4 ∧
    (univ.filter (fun f => ¬baseClass f)).card = 6 := by decide
theorem groupByFace (x y : ℝ) :
    (∑ f : Face, if baseClass f then x else y) = 4*x + 6*y := by
  rw [sum_ite]
  simp [counts.1,counts.2]

def aBoost := Real.arcosh (5/Real.sqrt 22)
def bBoost := Real.arcosh (13/11)
def signedAtlas (f : Face) : ℝ := if baseClass f then aBoost else -bBoost
def spinUnits (f : Face) : ℝ := if baseClass f then 5 else 2

theorem reggeFrequency (γ : ℝ) :
    γ * ∑ f, spinUnits f * signedAtlas f = γ*(20*aBoost - 12*bBoost) := by
  have h (f : Face) : spinUnits f * signedAtlas f =
      if baseClass f then 5*aBoost else -2*bBoost := by
    unfold spinUnits signedAtlas
    split <;> ring
  simp_rw [h]
  rw [groupByFace]
  ring

theorem shiftOffset (γ : ℝ) :
    γ * ∑ f, signedAtlas f = γ*(4*aBoost - 6*bBoost) := by
  unfold signedAtlas
  rw [groupByFace]
  ring

private theorem goodA : 1 < 5 / Real.sqrt 22 := by
  apply (lt_div_iff₀ (by positivity)).mpr
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 22 by norm_num)
  nlinarith [Real.sqrt_nonneg 22]
private theorem goodB : 1 < (13:ℝ)/11 := by norm_num
private theorem aCosh : Real.cosh aBoost = 5 / Real.sqrt 22 := Real.cosh_arcosh goodA.le
private theorem bCosh : Real.cosh bBoost = 13 / 11 := Real.cosh_arcosh goodB.le
private theorem cSq : (5 / Real.sqrt 22)^2 = (25:ℝ)/22 := by
  rw [div_pow,Real.sq_sqrt (show (0:ℝ) ≤ 22 by norm_num)]
  norm_num

theorem shift_is_negative (γ : ℝ) (hγ : 0 < γ) : γ*(4*aBoost - 6*bBoost) < 0 := by
  have lub : 5/Real.sqrt 22 < (13:ℝ)/11 := by
    nlinarith [cSq,goodA]
  have hab : aBoost < bBoost :=
    Real.strictMonoOn_arcosh (show 0 < 5/Real.sqrt 22 by positivity)
      (show (0:ℝ) < 13/11 by norm_num) lub
  have hb : 0 < bBoost := Real.arcosh_pos goodB
  exact mul_neg_of_pos_of_neg hγ (by linarith)

private theorem cosh5 (x : ℝ) : Real.cosh (5*x) =
    16*Real.cosh x ^ 5 - 20*Real.cosh x ^ 3 + 5*Real.cosh x := by
  rw [show 5*x=2*x+3*x by ring,Real.cosh_add,Real.cosh_two_mul,Real.cosh_three_mul,
    Real.sinh_two_mul,Real.sinh_three_mul]
  calc
    _ = (Real.cosh x ^ 2 + Real.sinh x ^ 2)*(4*Real.cosh x ^ 3 - 3*Real.cosh x) +
      2*Real.cosh x*(4*(Real.sinh x^2)^2+3*Real.sinh x^2) := by ring
    _ = _ := by rw [Real.sinh_sq]; ring

/-- The weighted frequency exhibits a near cancellation, yet is strictly
positive (and opposite in sign to the shift coefficients) without rounding. -/
theorem regge_is_positive (γ : ℝ) (hγ : 0 < γ) : 0 < γ*(20*aBoost-12*bBoost) := by
  have h5 : Real.cosh (5*aBoost) = (355/121) * (5/Real.sqrt 22) := by
    rw [cosh5,aCosh]
    calc _ = (5/Real.sqrt 22)*(16*((5/Real.sqrt 22)^2)^2 - 20*(5/Real.sqrt 22)^2 + 5) := by ring
         _ = _ := by rw [cSq]; ring
  have h3 : Real.cosh (3*bBoost) = 4069/1331 := by rw [Real.cosh_three_mul,bCosh]; norm_num
  have hsq : Real.cosh (3*bBoost)^2 < Real.cosh (5*aBoost)^2 := by
    rw [h3,h5,mul_pow,cSq]
    norm_num
  have hlt : Real.cosh (3*bBoost) < Real.cosh (5*aBoost) :=
    (sq_lt_sq₀ (Real.cosh_pos _).le (Real.cosh_pos _).le).mp hsq
  have h := Real.cosh_lt_cosh.mp hlt
  have ha : 0 < aBoost := Real.arcosh_pos goodA
  have hb : 0 < bBoost := Real.arcosh_pos goodB
  rw [abs_of_pos (by positivity),abs_of_pos (by positivity)] at h
  exact mul_pos hγ (by linarith)

#print axioms reggeFrequency
#print axioms shiftOffset
#print axioms shift_is_negative
#print axioms regge_is_positive
end
end LQG.SpinFoam.Benchmark
