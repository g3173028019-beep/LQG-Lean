import LQG.Phenomenology.HorizonVerlinde
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite-level, fixed-label entropy per puncture
Keeping k≥1 fixed and increasing the *even* number of spin-half punctures,
we derive the exponential rate of spherical conformal blocks directly from
the finite sine measure. This is not a microcanonical area ensemble, in
which labels or the level may scale with area. The puncture area is given
separately so the normalization is explicit.
-/
namespace LQG.Phenomenology.Horizon

open scoped BigOperators Topology
open Filter
noncomputable section

def spectralMass (k d : ℕ) : ℝ :=
  (2 / ((k:ℝ)+2)) * Real.sin (phase k (d+1))^2

theorem mass_nonneg (k d : ℕ) : 0 ≤ spectralMass k d := by unfold spectralMass; positivity

theorem normalized_measure (k : ℕ) : ∑ d ∈ Finset.range (k+1), spectralMass k d = 1 := by
  have h := verlinde_half k 0
  simpa [channels,spectralMass,Finset.mul_sum] using h.symm

theorem edge_angle (k : ℕ) : phase k (k+1) = Real.pi - phase k 1 := by
  have hk : (k : ℝ)+2 ≠ 0 := by positivity
  unfold phase; push_cast; field_simp [hk]; ring

theorem mode_angles {k d : ℕ} (hd : d ≤ k) :
    0 < phase k 1 ∧ phase k 1 ≤ phase k (d+1) ∧
    phase k (d+1) ≤ Real.pi - phase k 1 := by
  have hk : 0 < (k:ℝ)+2 := by positivity
  rw [← edge_angle]
  refine ⟨by unfold phase; positivity, ?_, ?_⟩
  · unfold phase
    apply div_le_div_of_nonneg_right _ hk.le
    gcongr
    exact_mod_cast (show 1 ≤ d+1 by omega)
  · unfold phase
    apply div_le_div_of_nonneg_right _ hk.le
    gcongr

theorem spectral_radius_pos {k : ℕ} (hk : 0 < k) : 0 < eig k 0 := by
  have h₁ := (mode_angles (d:=0) (k:=k) (by omega)).1
  have h₂ : phase k 1 < Real.pi/2 := by
    unfold phase
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    simp only [Nat.cast_one,one_mul]
    have h : 0 < (k : ℝ) * Real.pi := mul_pos (by exact_mod_cast hk) Real.pi_pos
    linarith
  exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],h₂⟩)

theorem extreme_weight_pos (k : ℕ) : 0 < spectralMass k 0 := by
  have ⟨ha,_,hb⟩ := mode_angles (k:=k) (d:=0) (by omega)
  have hs := Real.sin_pos_of_pos_of_lt_pi ha (by simpa using (show phase k 1 < Real.pi by linarith))
  unfold spectralMass
  exact mul_pos (by positivity) (sq_pos_of_pos hs)

theorem bounded_eigenvalue {k d : ℕ} (hd : d ≤ k) : |eig k d| ≤ eig k 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := mode_angles hd
  have hpi : phase k (d+1) ≤ Real.pi := by linarith
  have hup := Real.cos_le_cos_of_nonneg_of_le_pi h₀.le hpi h₁
  have hlo := Real.cos_le_cos_of_nonneg_of_le_pi (h₀.le.trans h₁) (by linarith : Real.pi-phase k 1≤Real.pi) h₂
  rw [Real.cos_pi_sub] at hlo
  apply abs_le.mpr
  unfold eig
  constructor <;> linarith

theorem growth_bounds (k n : ℕ) :
    spectralMass k 0*(eig k 0)^(2*n) ≤ (channels k (2*n) 0 : ℝ) ∧
    (channels k (2*n) 0 : ℝ) ≤ (eig k 0)^(2*n) := by
  have he : (channels k (2*n) 0 : ℝ) =
      ∑ d ∈ Finset.range (k+1), spectralMass k d*(eig k d)^(2*n) := by
    rw [verlinde_half,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    simp only [spectralMass,eig]; ring
  rw [he]
  constructor
  · exact Finset.single_le_sum (f := fun d => spectralMass k d*(eig k d)^(2*n))
      (fun d _ => mul_nonneg (mass_nonneg _ _) (by rw [← pow_abs_two_mul]; positivity)) (by simp)
  · calc
      _ ≤ ∑ d ∈ Finset.range (k+1), spectralMass k d*(eig k 0)^(2*n) := by
        apply Finset.sum_le_sum; intro d hd
        apply mul_le_mul_of_nonneg_left _ (mass_nonneg _ _)
        rw [← pow_abs_two_mul]
        exact pow_le_pow_left₀ (abs_nonneg _) (bounded_eigenvalue (by simpa using hd)) _
      _ = _ := by rw [← Finset.sum_mul,normalized_measure,one_mul]

/-- S(2n)/(2n) tends to log[2 cos(π/(k+2))] at fixed k. -/
theorem fixed_level_entropy_rate {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => Real.log (channels k (2*n) 0 : ℝ)/(2*(n:ℝ)))
      atTop (𝓝 (Real.log (eig k 0))) := by
  have hc := spectral_radius_pos hk
  have hw := extreme_weight_pos k
  have hs : Tendsto (fun n : ℕ => (Real.log (spectralMass k 0)/2)/(n:ℝ)+Real.log (eig k 0))
      atTop (𝓝 (Real.log (eig k 0))) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log (spectralMass k 0)/2)).add_const
      (Real.log (eig k 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have hp := mul_pos hw (pow_pos hc (2*n))
    have h := Real.log_le_log hp (growth_bounds k n).1
    rw [Real.log_mul hw.ne' (pow_pos hc _).ne',Real.log_pow] at h
    push_cast at h
    apply (le_div_iff₀ (mul_pos (by norm_num) hn')).2
    calc
      _ = Real.log (spectralMass k 0) + (2*(n:ℝ))*Real.log (eig k 0) := by field_simp [hn'.ne']
      _ ≤ _ := h
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have hh := growth_bounds k n
    have h := Real.log_le_log ((mul_pos hw (pow_pos hc _)).trans_le hh.1) hh.2
    rw [Real.log_pow] at h; push_cast at h
    apply (div_le_iff₀ (mul_pos (by norm_num) hn')).2
    linarith

theorem half_puncture_area (γ l2 : ℝ) :
    8*Real.pi*γ*l2*Real.sqrt ((1/2 : ℝ)*(1/2+1))=4*Real.pi*γ*l2*Real.sqrt 3 := by
  have h : Real.sqrt ((1/2 : ℝ)*(1/2+1))=Real.sqrt 3/2 := by
    have hh := Real.sq_sqrt (by norm_num : 0≤(1/2:ℝ)*(1/2+1))
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ)),Real.sqrt_nonneg ((1/2:ℝ)*(1/2+1)),Real.sqrt_nonneg (3:ℝ)]
  rw [h]; ring

end
end LQG.Phenomenology.Horizon

#print axioms LQG.Phenomenology.Horizon.fixed_level_entropy_rate
