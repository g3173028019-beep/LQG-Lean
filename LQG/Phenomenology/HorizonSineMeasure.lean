import LQG.Phenomenology.HorizonHalfSpinFusion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Finite sine measure of the SU(2)$_k$ Verlinde sum
Here we derive the exact discrete sine orthogonality that normalizes the
vacuum endpoint. The proof telescopes real trigonometric functions; it does
not posit a diagonalization or use an asymptotic continuum replacement.
-/
namespace LQG.Phenomenology.Horizon

open scoped BigOperators
noncomputable section

def phase (k m : ℕ) : ℝ := m * Real.pi / ((k : ℝ)+2)

def mode (k d j : ℕ) : ℝ := Real.sin (((j:ℝ)+1)*phase k (d+1))
def eig (k d : ℕ) : ℝ := 2 * Real.cos (phase k (d+1))

private theorem sine_cos_step (a u : ℝ) :
    2 * Real.sin a * Real.cos u = Real.sin (u+a) - Real.sin (u-a) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

private theorem cosine_telescope (n : ℕ) (a : ℝ) :
    (2*Real.sin (a/2)) * (∑ d ∈ Finset.range n, Real.cos (((d:ℝ)+1)*a)) =
      Real.sin (((n:ℝ)+(1:ℝ)/2)*a) - Real.sin (a/2) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero, zero_add]
    rw [show (1:ℝ)/2*a=a/2 by ring]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    have hs := sine_cos_step (a/2) (((n:ℝ)+1)*a)
    rw [show ((n:ℝ)+1)*a+a/2 = ((n:ℝ)+1+1/2)*a by ring,
      show ((n:ℝ)+1)*a-a/2 = ((n:ℝ)+1/2)*a by ring] at hs
    linarith

def cosineSum (k m : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (k+1), Real.cos (((d:ℝ)+1)*phase k m)

theorem cosine_sum_zero (k : ℕ) : cosineSum k 0 = (k:ℝ)+1 := by
  simp [cosineSum, phase]

theorem cosine_sum_interior (k m : ℕ) (hm : 0 < m) (h2 : m < 2*(k+2)) :
    cosineSum k m = -(1 + (-1 : ℝ)^m)/2 := by
  have hk : 0 < (k : ℝ)+2 := by positivity
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have h2' : (m:ℝ)<2*((k:ℝ)+2) := by exact_mod_cast h2
  have hpos : 0 < phase k m / 2 := by unfold phase; positivity
  have hpi : phase k m/2 < Real.pi := by
    unfold phase
    rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ hk]
    nlinarith [mul_lt_mul_of_pos_right h2' Real.pi_pos]
  have hz : 2*Real.sin (phase k m/2) ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hpos hpi).ne'
  apply mul_left_cancel₀ hz
  unfold cosineSum
  rw [cosine_telescope, Nat.cast_succ]
  have he : ((k:ℝ)+1+1/2)*phase k m = (m:ℝ)*Real.pi - phase k m/2 := by
    unfold phase
    field_simp [hk.ne']
    <;> ring
  rw [he, Real.sin_nat_mul_pi_sub]
  ring

private theorem mode_product (k d j : ℕ) :
    2 * (mode k d 0 * mode k d j) =
    Real.cos (((d:ℝ)+1)*phase k j) - Real.cos (((d:ℝ)+1)*phase k (j+2)) := by
  let a := phase k (d+1)
  change 2 * (Real.sin (((0:ℕ):ℝ)+1 |> (· * a)) * Real.sin (((j:ℝ)+1)*a)) = _
  have hm : ((d:ℝ)+1)*phase k j = ((j:ℝ)+1)*a - a := by dsimp [phase,a]; push_cast; ring
  have hp : ((d:ℝ)+1)*phase k (j+2) = ((j:ℝ)+1)*a+a := by dsimp [phase,a]; push_cast; ring
  rw [hm, hp, Real.cos_sub, Real.cos_add]
  simp
  <;> ring

theorem sine_vacuum_orthogonal (k j : ℕ) (hj : j ≤ k) :
    (2 / ((k:ℝ)+2)) * (∑ d ∈ Finset.range (k+1), mode k d 0 * mode k d j) =
      if j=0 then 1 else 0 := by
  have hsum : 2 * (∑ d ∈ Finset.range (k+1), mode k d 0 * mode k d j) =
      cosineSum k j - cosineSum k (j+2) := by
    rw [Finset.mul_sum, cosineSum, cosineSum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun d _ => mode_product k d j)
  have hk : 0 < (k:ℝ)+2 := by positivity
  have hfactor : (2 / ((k:ℝ)+2)) * (∑ d ∈ Finset.range (k+1), mode k d 0 * mode k d j) =
      (cosineSum k j - cosineSum k (j+2)) / ((k:ℝ)+2) := by
    rw [← hsum]; ring
  rw [hfactor, cosine_sum_interior k (j+2) (by omega) (by omega)]
  rcases j with _|j
  · rw [cosine_sum_zero]; norm_num; field_simp [hk.ne']; ring
  · rw [cosine_sum_interior k (j+1) (by omega) (by omega)]
    simp [pow_add]
    <;> ring

end
end LQG.Phenomenology.Horizon

#print axioms LQG.Phenomenology.Horizon.sine_vacuum_orthogonal
