import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Actual inverse-triad coefficient of the original scheme-A hybrid
Gowdy source (1005.5654 App.B2; canonical-gowdy-hybrid-constraint.md):
b(v) is c v^(1/3)| (v+1)^(1/3)−|v−1|^(1/3)|. Positive constants
are absorbed in κ for B(v)=κ b_normalized(v)^2. The bound includes
the genuine first semilattice site, not an asymptotic substituted row. -/
namespace LQG.Phenomenology.GowdyOriginalTriadTailRepair
open scoped Topology
open Filter
set_option maxHeartbeats 500000

noncomputable def cubeRoot (v : ℝ) : ℝ := v^(1/3:ℝ)
noncomputable def b (v : ℝ) : ℝ :=
  cubeRoot v * abs (cubeRoot (v+1)-cubeRoot (abs (v-1)))
noncomputable def volume (ε : ℝ) (n : ℕ) : ℝ := ε+2*(n:ℝ)
def x (n : ℕ) : ℝ := (n:ℝ)+1
noncomputable def B (κ ε : ℝ) (n : ℕ) : ℝ := κ*b (volume ε n)^2

lemma cubeRoot_cube (v : ℝ) (hv : 0 ≤ v) : cubeRoot v^3 = v := by
  rw [cubeRoot, ← Real.rpow_natCast, ← Real.rpow_mul hv,
    show (1/3:ℝ)*((3:ℕ):ℝ)=1 by norm_num, Real.rpow_one]

lemma cubeRoot_sq (v : ℝ) (hv : 0 ≤ v) : cubeRoot v^2 = v^(2/3:ℝ) := by
  rw [cubeRoot, ← Real.rpow_natCast, ← Real.rpow_mul hv,
    show (1/3:ℝ)*((2:ℕ):ℝ)=2/3 by norm_num]

lemma b_nonneg (v : ℝ) (hv : 0 ≤ v) : 0 ≤ b v :=
  mul_nonneg (Real.rpow_nonneg hv _) (abs_nonneg _)

/-- Exact original cube-root difference estimate on every volume v≥1. -/
theorem actual_b_inverse_third (v : ℝ) (hv : 1 ≤ v) :
    b v ≤ 2*v^(-1/3:ℝ) := by
  let a := cubeRoot (v+1)
  let c := cubeRoot (v-1)
  have ha : 0 ≤ a := Real.rpow_nonneg (by linarith) _
  have hc : 0 ≤ c := Real.rpow_nonneg (by linarith) _
  have hca : c ≤ a := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have ha3 : a^3=v+1 := cubeRoot_cube _ (by linarith)
  have hc3 : c^3=v-1 := cubeRoot_cube _ (by linarith)
  have hfactor : (a-c)*(a^2+a*c+c^2)=2 := by
    calc
      (a-c)*(a^2+a*c+c^2) = a^3-c^3 := by ring
      _ = 2 := by linarith
  have hsq : v^(2/3:ℝ) ≤ a^2 :=
    (Real.rpow_le_rpow (by linarith) (show v≤v+1 by linarith) (by norm_num : 0≤(2/3:ℝ))).trans_eq
      (cubeRoot_sq _ (by linarith)).symm
  have hden : v^(2/3:ℝ) ≤ a^2+a*c+c^2 := by
    linarith [mul_nonneg ha hc, sq_nonneg c]
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hdiff : a-c ≤ 2/v^(2/3:ℝ) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hv0 _)).2
    exact (mul_le_mul_of_nonneg_left hden (sub_nonneg.mpr hca)).trans_eq hfactor
  unfold b
  rw [abs_of_nonneg (by linarith : 0 ≤ v-1)]
  change cubeRoot v*|a-c| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr hca)]
  calc
    cubeRoot v*(a-c) ≤ cubeRoot v*(2/v^(2/3:ℝ)) :=
      mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg hv0.le _)
    _ = 2*(v^(1/3:ℝ)/v^(2/3:ℝ)) := by unfold cubeRoot; ring
    _ = 2*v^(-1/3:ℝ) := by rw [← Real.rpow_sub hv0]; congr 1 <;> ring

lemma x_one_le (n : ℕ) : 1 ≤ x n := by unfold x; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
lemma volume_pos (ε : ℝ) (n : ℕ) (hε : 0 < ε) : 0 < volume ε n := by unfold volume; positivity

/-- Uniform inverse-volume decay on the true semilattice ε+2n,
including the finitely exceptional n=0 coefficient exactly. -/
theorem actual_B_decay (κ ε : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hε' : ε ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 ≤ B κ ε n ∧ B κ ε n ≤ C*(x n)^(-2/3:ℝ) := by
  let A := (4*κ)*ε^(-2/3:ℝ)
  let C := B κ ε 0+A
  have hA : 0 ≤ A := by dsimp [A]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hε.le _)
  have hB0 : 0 ≤ B κ ε 0 := by unfold B; positivity
  have hC : 0 ≤ C := add_nonneg hB0 hA
  refine ⟨C,hC,fun n => ⟨by unfold B; positivity, ?_⟩⟩
  by_cases h0 : n=0
  · subst n
    have hx : x 0 = 1 := by norm_num [x]
    rw [hx, Real.one_rpow, mul_one]
    exact le_add_of_nonneg_right hA
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have hv : 1 ≤ volume ε n := by unfold volume; linarith
  have hv0 : 0 < volume ε n := volume_pos ε n hε
  have hx0 : 0 < x n := zero_lt_one.trans_le (x_one_le n)
  have hlow : ε*x n ≤ volume ε n := by
    unfold x volume
    nlinarith [mul_nonneg (sub_nonneg.mpr hε') (Nat.cast_nonneg n : 0≤(n:ℝ))]
  have hpow : (volume ε n ^(-1/3:ℝ))^2 = volume ε n ^(-2/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv0.le,
      show (-1/3:ℝ)*((2:ℕ):ℝ)=(-2/3:ℝ) by norm_num]
  calc
    B κ ε n ≤ κ*(2*volume ε n ^(-1/3:ℝ))^2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (b_nonneg _ hv0.le) (actual_b_inverse_third _ hv) 2) hκ
    _ = (4*κ)*volume ε n ^(-2/3:ℝ) := by rw [mul_pow,hpow]; ring
    _ ≤ (4*κ)*(ε*x n)^(-2/3:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hε hx0) hlow (by norm_num))
        (by positivity)
    _ = A*(x n)^(-2/3:ℝ) := by rw [Real.mul_rpow hε.le hx0.le]; dsimp [A]; ring
    _ ≤ C*(x n)^(-2/3:ℝ) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB0) (Real.rpow_nonneg hx0.le _)


#print axioms actual_b_inverse_third
#print axioms actual_B_decay
end LQG.Phenomenology.GowdyOriginalTriadTailRepair
