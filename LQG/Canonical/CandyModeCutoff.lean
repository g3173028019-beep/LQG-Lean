import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-! # A finite-graph cutoff in the 2026 two-leg candy model
Assanioussi and Livine, arXiv:2601.21644v2, PDF p.17 Eq.(67) and Fig.3 p.18
(HTML (73)). Their Jacobi parameter k is the coefficient of sn² under the
elliptic-integral radical, so the displayed speed bound involves √k, not k.
For unequal nonzero boundary areas, the value stated after that inequality is the
bound on √k, and the bound on k is its square. We also derive the very same bound
independently from the allowed maximal area-difference amplitude.
Reference https://arxiv.org/pdf/2601.21644v2#page=17 .
This corrects the allowed-mode interval, not the basic ODE or qualitative regimes.
-/
namespace LQG.Canonical.Candy
noncomputable section

def allowedSpeed (k X Y : ℝ) : Prop := 2*Real.sqrt k/(1+k) ≤ 2*X*Y/(X^2+Y^2)

private theorem saturating_ratio (u v : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    2*u/(1+u^2) ≤ 2*v/(1+v^2) ↔ u ≤ v := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have huvm : u*v ≤ v := by nlinarith [mul_nonneg (sub_nonneg.mpr hu1) hv]
  constructor
  · intro h
    by_contra! hn
    have hvlt : v < 1 := hn.trans_le hu1
    have prod := mul_pos (sub_pos.mpr hn) (sub_pos.mpr (huvm.trans_lt hvlt))
    nlinarith
  · intro h
    have prod := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (huvm.trans hv1))
    nlinarith

private theorem allowed_sorted (k X Y : ℝ) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (hX : 0 ≤ X) (hY : 0 < Y) (hord : X ≤ Y) :
    allowedSpeed k X Y ↔ k ≤ (X/Y)^2 := by
  have hr : 0 ≤ X/Y := div_nonneg hX hY.le
  have hr1 : X/Y ≤ 1 := (div_le_one hY).mpr hord
  have hs : Real.sqrt k ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by simpa using hk1⟩
  have hh := saturating_ratio (Real.sqrt k) (X/Y) (Real.sqrt_nonneg _) hs hr hr1
  have denom : X^2+Y^2 ≠ 0 := by positivity
  have toRatio : 2*(X/Y)/(1+(X/Y)^2) = 2*X*Y/(X^2+Y^2) := by
    field_simp; ring
  rw [Real.sq_sqrt hk, toRatio, Real.sqrt_le_iff, and_iff_right hr] at hh
  exact hh

/-- Exact necessary and sufficient condition for the source's displayed speed inequality. -/
theorem exact_speed_cutoff (k X Y : ℝ) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (hX : 0 < X) (hY : 0 < Y) :
    allowedSpeed k X Y ↔ k ≤ (min X Y/max X Y)^2 := by
  rcases le_total X Y with h | h
  · simpa [min_eq_left h, max_eq_right h] using allowed_sorted k X Y hk hk1 hX.le hY h
  · rw [min_eq_right h, max_eq_left h]
    simpa only [allowedSpeed, add_comm (X^2) (Y^2), mul_assoc, mul_comm X Y] using
      allowed_sorted k Y X hk hk1 hY.le hX h

/-- Independent geometric check from Eq.(64) (HTML (70)): if
A²amp = (X²+Y²) k/(1+k), Aamp ≤ min(X,Y) gives the same cutoff. -/
theorem exact_amplitude_cutoff (k X Y : ℝ) (hk : 0 ≤ k) (hX : 0 < X) (hY : 0 < Y) :
    (X^2+Y^2)*k/(1+k) ≤ (min X Y)^2 ↔ k ≤ (min X Y/max X Y)^2 := by
  have h1 : 0 < 1+k := by linarith
  rcases le_total X Y with h | h
  · rw [min_eq_left h, max_eq_right h, div_le_iff₀ h1, div_pow, le_div_iff₀ (sq_pos_of_pos hY)]
    constructor <;> intro hh <;> nlinarith
  · rw [min_eq_right h, max_eq_left h, div_le_iff₀ h1, div_pow, le_div_iff₀ (sq_pos_of_pos hX)]
    constructor <;> intro hh <;> nlinarith

/-- The numerical example in Fig.3. The given speed bound saturates at 9/25; the
printed proposed cutoff 3/5 is itself excluded. Exact rationals, not floating output. -/
theorem figure_three : allowedSpeed (9/25) 3 5 ∧ ¬ allowedSpeed (3/5) 3 5 := by
  constructor
  · rw [exact_speed_cutoff _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [exact_speed_cutoff _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num

theorem soliton_endpoint (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    allowedSpeed 1 X Y ↔ X=Y := by
  unfold allowedSpeed
  rw [Real.sqrt_one]
  have hden : 0 < X^2+Y^2 := by positivity
  rw [le_div_iff₀ hden]
  norm_num
  constructor
  · intro h; nlinarith [sq_nonneg (X-Y)]
  · rintro rfl; nlinarith

#print axioms exact_speed_cutoff
#print axioms exact_amplitude_cutoff
#print axioms figure_three
end
end LQG.Canonical.Candy
