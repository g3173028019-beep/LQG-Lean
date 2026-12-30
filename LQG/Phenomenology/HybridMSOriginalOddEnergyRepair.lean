import LQG.Phenomenology.HybridMSOriginalEnergyIdentityRepair

/-! Actual original odd Λ₀ geometry row on the exact Q edge-energy
representation. The true form bound ‖Λ₀ u‖≤2‖Q^(1/2)u‖ is derived
on the full half-lattice with the actual zero endpoint, not assumed
as a bounded surrogate. -/
namespace LQG.Phenomenology.HybridMSOriginalOddEnergyRepair
open HybridMSOriginalEnergyRepair (Geo grad chi)
open scoped BigOperators ENNReal
local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxHeartbeats 400000

noncomputable def Rrow (e : ℕ→ℂ) : ℕ→ℂ
  | 0 => 0
  | n+1 => Complex.I*(Real.sqrt ((n:ℝ)+1):ℂ)*
      (e (n+1)/(Real.sqrt ((n:ℝ)+3/2):ℂ)+e n/(Real.sqrt ((n:ℝ)+1/2):ℂ))

noncomputable def higher (e : ℕ→ℂ) (n : ℕ) : ℝ :=
  (n:ℝ)/((n:ℝ)+1/2)*‖e n‖^2
noncomputable def lower (e : ℕ→ℂ) (n : ℕ) : ℝ :=
  ((n:ℝ)+1)/((n:ℝ)+1/2)*‖e n‖^2

lemma norm_add_sq (u v : ℂ) : ‖u+v‖^2≤2*(‖u‖^2+‖v‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg (u+v)) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖-‖v‖)]

/-- Exact original odd row bound, with the two neighboring edge
coefficients paid by their actual n+1/2 weights. -/
theorem actual_odd_row_bound (e : ℕ→ℂ) (n : ℕ) :
    ‖Rrow e (n+1)‖^2≤2*(higher e (n+1)+lower e n) := by
  have ha : 0<(n:ℝ)+1/2 := by positivity
  have hb : 0<(n:ℝ)+3/2 := by positivity
  rw [Rrow,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
    sq_abs,Real.sq_sqrt (by positivity : 0≤(n:ℝ)+1)]
  calc
    _ ≤ ((n:ℝ)+1)*(2*(‖e (n+1)/(Real.sqrt ((n:ℝ)+3/2):ℂ)‖^2+
        ‖e n/(Real.sqrt ((n:ℝ)+1/2):ℂ)‖^2)) :=
      mul_le_mul_of_nonneg_left (norm_add_sq _ _) (by positivity)
    _ = _ := by
      simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs,
        Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,higher,lower,Nat.cast_add,Nat.cast_one]
      have he : (n:ℝ)+1+1/2=(n:ℝ)+3/2 := by ring
      rw [he]
      field_simp [ha.ne',hb.ne']
      <;> ring

lemma higher_summable (e : ℕ→ℂ) (he : Summable (fun n=>‖e n‖^2)) :
    Summable (higher e) := by
  apply he.of_nonneg_of_le (fun n=>by unfold higher; positivity)
  intro n
  unfold higher
  simpa using mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by positivity : 0<(n:ℝ)+1/2)).2 (by linarith : (n:ℝ)≤1*((n:ℝ)+1/2))) (sq_nonneg ‖e n‖)
lemma lower_summable (e : ℕ→ℂ) (he : Summable (fun n=>‖e n‖^2)) :
    Summable (lower e) := by
  apply (he.mul_left 2).of_nonneg_of_le (fun n=>by unfold lower; positivity)
  intro n
  unfold lower
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by positivity : 0<(n:ℝ)+1/2)).2 (by linarith [show (0:ℝ)≤(n:ℝ) from Nat.cast_nonneg n] :
      ((n:ℝ)+1)≤2*((n:ℝ)+1/2))) (sq_nonneg _)

lemma edge_weights_sum (e : ℕ→ℂ) (n : ℕ) :
    higher e n+lower e n=2*‖e n‖^2 := by
  unfold higher lower
  field_simp [show (n:ℝ)+1/2≠0 by positivity]
  <;> ring

/-- Full infinite true odd form contraction. The endpoint contribution
is exactly paid by the n=0 lower coefficient; no boundary volume is
added to the physical spectrum. -/
theorem actual_odd_energy_bound (e : ℕ→ℂ) (he : Summable (fun n=>‖e n‖^2)) :
    Summable (fun n=>‖Rrow e n‖^2) ∧
      (∑' n,‖Rrow e n‖^2)≤4*(∑' n,‖e n‖^2) := by
  have hh := higher_summable e he
  have hl := lower_summable e he
  have hhs : Summable (fun n=>higher e (n+1)) := (summable_nat_add_iff 1).mpr hh
  have hdom := (hhs.add hl).mul_left 2
  have hs := hdom.of_nonneg_of_le (fun n=>sq_nonneg _) (actual_odd_row_bound e)
  have hb : Summable (fun n=>‖Rrow e n‖^2) := (summable_nat_add_iff 1).mp hs
  refine ⟨hb,?_⟩
  rw [hb.tsum_eq_zero_add,show Rrow e 0=0 by rfl,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add]
  calc
    _ ≤ ∑' n,2*(higher e (n+1)+lower e n) := hs.tsum_le_tsum (actual_odd_row_bound e) hdom
    _ = 2*((∑' n,higher e n)+(∑' n,lower e n)) := by
      rw [tsum_mul_left,Summable.tsum_add hhs hl,hh.tsum_eq_zero_add]
      simp [higher]
    _ = _ := by rw [← hh.tsum_add hl]; simp_rw [edge_weights_sum]; rw [tsum_mul_left]; ring

/-- Identifies the actual physical odd row with the full weighted
edge representation, using the exact same Q source and volume weights. -/
theorem actual_original_Lambda_edge (c : ℝ) (f : ℕ→ℂ) (hc : 0<c) (n : ℕ) :
    Rrow (grad c f) (n+1)=
      Complex.I*(Real.sqrt c:ℂ)*(Real.sqrt ((n:ℝ)+1):ℂ)*
        (chi f (n+2)-chi f n) := by
  have ha : 0<Real.sqrt ((n:ℝ)+1/2) := Real.sqrt_pos.2 (by positivity)
  have hb : 0<Real.sqrt ((n:ℝ)+3/2) := Real.sqrt_pos.2 (by positivity)
  have haC : (Real.sqrt ((n:ℝ)+1/2):ℂ)≠0 := by exact_mod_cast ha.ne'
  have hbC : (Real.sqrt ((n:ℝ)+3/2):ℂ)≠0 := by exact_mod_cast hb.ne'
  rw [Rrow,grad,grad,Nat.cast_add,Nat.cast_one,
    show (n:ℝ)+1+1/2=(n:ℝ)+3/2 by ring,
    Real.sqrt_mul hc.le,Real.sqrt_mul hc.le,Complex.ofReal_mul,Complex.ofReal_mul]
  field_simp [haC,hbC]
  <;> ring

#print axioms actual_odd_row_bound
#print axioms actual_odd_energy_bound
#print axioms actual_original_Lambda_edge
end LQG.Phenomenology.HybridMSOriginalOddEnergyRepair
