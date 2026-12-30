import LQG.Phenomenology.HybridMSOriginalEnergyRepair
import LQG.Phenomenology.HybridMSOriginalOddEnergyRepair

/-! The original physical half-line finite form-core taper used in
hybrid-gauge-invariant-odd-omega-domain.md §4. The true volume factor
n and bond factor n+1/2 are both retained in the cutoff error. -/
namespace LQG.Phenomenology.HybridMSOriginalFormTaperRepair
open HybridMSOriginalEnergyRepair (chi grad chi_sq grad_sq)
open HybridMSOriginalOddEnergyRepair (norm_add_sq)
open scoped Topology BigOperators
open Filter
set_option maxHeartbeats 400000

noncomputable def taper (N n : ℕ) : ℝ :=
  min 1 (((2*N-n:ℕ):ℝ)/(N:ℝ))
lemma taper_bounds (N n : ℕ) : 0≤taper N n ∧ taper N n≤1 := by
  unfold taper
  exact ⟨le_min (by norm_num) (by positivity),min_le_left _ _⟩
lemma taper_inner (N n : ℕ) (hN : 0<N) (hn : n≤N) : taper N n=1 := by
  unfold taper
  apply min_eq_left
  apply (le_div_iff₀ (by exact_mod_cast hN : 0<(N:ℝ))).2
  rw [one_mul]
  exact_mod_cast (by omega : N≤2*N-n)
lemma taper_outer (N n : ℕ) (hn : 2*N≤n) : taper N n=0 := by
  simp [taper,Nat.sub_eq_zero_of_le hn]

lemma taper_neighbor_monotone (N n : ℕ) : taper N (n+1)≤taper N n := by
  unfold taper
  apply min_le_min_left
  exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.sub_le_sub_left (Nat.le_succ n) (2*N)))
    (Nat.cast_nonneg N)
lemma taper_neighbor_slope (N n : ℕ) (hN : 0<N) :
    taper N n-taper N (n+1)≤1/(N:ℝ) := by
  have h : ((2*N-n:ℕ):ℝ)/(N:ℝ) ≤ ((2*N-(n+1):ℕ):ℝ)/(N:ℝ)+1/(N:ℝ) := by
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    exact_mod_cast (by omega : 2*N-n≤2*N-(n+1)+1)
  unfold taper
  by_cases h' : ((2*N-(n+1):ℕ):ℝ)/(N:ℝ)≤1
  · rw [min_eq_right h']
    linarith [min_le_right (1:ℝ) (((2*N-n:ℕ):ℝ)/(N:ℝ))]
  · rw [min_eq_left (le_of_not_ge h')]
    linarith [min_le_left (1:ℝ) (((2*N-n:ℕ):ℝ)/(N:ℝ)),
      show 0≤1/(N:ℝ) by positivity]

noncomputable def cut (N : ℕ) (f : ℕ→ℂ) (n : ℕ) : ℂ := (taper N n:ℂ)*f n
noncomputable def rem (N : ℕ) (f : ℕ→ℂ) (n : ℕ) : ℂ := f n-cut N f n
theorem cut_actual_finite (N : ℕ) (f : ℕ→ℂ) :
    ∀ n,2*N≤n→cut N f n=0 := by
  intro n hn
  simp [cut,taper_outer N n hn]

lemma rem_factor (N : ℕ) (f : ℕ→ℂ) (n : ℕ) :
    rem N f n=((1-taper N n:ℝ):ℂ)*f n := by
  simp only [rem,cut,Complex.ofReal_sub,Complex.ofReal_one]
  ring
lemma rem_inner (N : ℕ) (hN : 0<N) (f : ℕ→ℂ) (n : ℕ) (hn : n≤N) :
    rem N f n=0 := by rw [rem_factor,taper_inner N n hN hn];simp

lemma rem_bound (N : ℕ) (f : ℕ→ℂ) (n : ℕ) :
    ‖rem N f n‖^2≤‖f n‖^2 := by
  rw [rem_factor,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (taper_bounds N n).2)]
  apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (taper_bounds N n).2) (norm_nonneg _))
  calc
    _ ≤ 1*‖f n‖ := mul_le_mul_of_nonneg_right (by linarith [(taper_bounds N n).1]) (norm_nonneg _)
    _ = _ := one_mul _

/-- Exact original weighted bond product rule, with the finite taper
error located on the two actual neighboring physical sites. -/
theorem actual_taper_product (c : ℝ) (N : ℕ) (f : ℕ→ℂ) (n : ℕ) :
    grad c (rem N f) n =
      ((1-taper N (n+1):ℝ):ℂ)*grad c f n+
      ((taper N n-taper N (n+1):ℝ):ℂ)*
          (Real.sqrt (c*((n:ℝ)+1/2)):ℂ)*chi f n := by
  have h : ∀ k : ℕ,chi (rem N f) k=((1-taper N k:ℝ):ℂ)*chi f k := by
    intro k
    rw [chi,rem_factor,chi]
    ring
  rw [grad,h,h,grad]
  simp only [Complex.ofReal_sub,Complex.ofReal_one]
  ring

/-- Actual finite form-core slope error, including the physical factor
n from χ=√n f and the grounded bond weight n+1/2. -/
theorem actual_taper_slope_error (c : ℝ) (hc : 0≤c) (N : ℕ) (hN : 0<N) (f : ℕ→ℂ) (n : ℕ) :
    ‖((taper N n-taper N (n+1):ℝ):ℂ)*
      (Real.sqrt (c*((n:ℝ)+1/2)):ℂ)*chi f n‖^2≤4*c*‖f n‖^2 := by
  by_cases hl : n<N
  · rw [taper_inner N n hN (by omega),taper_inner N (n+1) hN (by omega)]
    simp
    positivity
  by_cases hr : 2*N≤n
  · rw [taper_outer N n hr,taper_outer N (n+1) (by omega)]
    simp
    positivity
  have hm := sub_nonneg.mpr (taper_neighbor_monotone N n)
  have hs := taper_neighbor_slope N n hN
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hm,mul_pow,mul_pow,sq_abs,Real.sq_sqrt (by positivity),chi_sq]
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  have hn1 : (n:ℝ)+1/2≤2*(N:ℝ) := by
    have h : ((n:ℝ)+1)≤2*(N:ℝ) := by exact_mod_cast (by omega : n+1≤2*N)
    linarith
  have hn2 : (n:ℝ)≤2*(N:ℝ) := by exact_mod_cast (by omega : n≤2*N)
  have hsq := pow_le_pow_left₀ hm hs 2
  calc
    _ ≤ (1/(N:ℝ))^2*(c*((n:ℝ)+1/2))*((n:ℝ)*‖f n‖^2) := by gcongr
    _ ≤ (1/(N:ℝ))^2*(c*(2*(N:ℝ)))*(2*(N:ℝ)*‖f n‖^2) := by gcongr
    _ = _ := by field_simp [hNp.ne'] <;> ring

theorem actual_taper_energy_point (c : ℝ) (hc : 0≤c) (N : ℕ) (hN : 0<N) (f : ℕ→ℂ) (n : ℕ) :
    ‖grad c (rem N f) n‖^2≤2*‖grad c f n‖^2+8*c*‖f n‖^2 := by
  rw [actual_taper_product]
  have hs := actual_taper_slope_error c hc N hN f n
  have ht : ‖((1-taper N (n+1):ℝ):ℂ)*grad c f n‖^2≤‖grad c f n‖^2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (taper_bounds N (n+1)).2)]
    apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (taper_bounds N (n+1)).2) (norm_nonneg _))
    calc
      _ ≤ 1*‖grad c f n‖ := mul_le_mul_of_nonneg_right
        (by linarith [(taper_bounds N (n+1)).1]) (norm_nonneg _)
      _ = _ := one_mul _
  exact (HybridMSOriginalOddEnergyRepair.norm_add_sq _ _).trans (by linarith)

theorem actual_taper_zero_bonds (c : ℝ) (N : ℕ) (hN : 0<N) (f : ℕ→ℂ) (n : ℕ) (hn : n<N) :
    grad c (rem N f) n=0 := by
  unfold grad chi
  rw [rem_inner N hN f n (by omega),rem_inner N hN f (n+1) (by omega)]
  simp

#print axioms cut_actual_finite
#print axioms actual_taper_product
#print axioms actual_taper_slope_error
#print axioms actual_taper_energy_point
#print axioms actual_taper_zero_bonds
end LQG.Phenomenology.HybridMSOriginalFormTaperRepair
