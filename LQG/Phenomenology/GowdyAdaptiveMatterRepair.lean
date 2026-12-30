import LQG.Phenomenology.GowdyAdaptiveWeightRepair
import LQG.Phenomenology.GowdyOriginalFockBasisRepair
import LQG.Phenomenology.GowdyOriginalTriadTailRepair

/-! Original adaptive Mourre lower matter threshold and actual high-energy
bad-region projection on the full volume × occupation Hilbert space.
No finite mode or volume cutoff appears in the resulting estimate. -/
namespace LQG.Phenomenology.GowdyAdaptiveMatterRepair
open GowdyAdaptiveWeightRepair
open GowdyOriginalFockRepair (Occ energy energy_nonneg)
open GowdyOriginalTriadTailRepair (x x_one_le)
open scoped BigOperators ENNReal
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxHeartbeats 500000

theorem m_nonneg (κ ε x E : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hx : 1 ≤ x) (hE : 0 ≤ E) : 0 ≤ m κ ε x E := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hb : 0 ≤ ε+2*(x-1) := by linarith
  unfold m
  positivity

/-- Exact lower inverse-volume coefficient from the original ε+2n
sublattice, not from an assumed comparability symbol. -/
theorem actual_m_lower (κ ε x E : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hε' : ε ≤ 2)
    (hx : 1 ≤ x) (hE : 0 ≤ E) :
    (κ*ε^(2/3:ℝ))*x^(-1/3:ℝ)*E ≤ m κ ε x E := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hb : ε*x ≤ ε+2*(x-1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hε') (sub_nonneg.mpr hx)]
  have hA := Real.rpow_le_rpow (mul_nonneg hε.le hx0.le) hb (by norm_num : 0≤(2/3:ℝ))
  have hxp : x^(2/3:ℝ)/x = x^(-1/3:ℝ) := by
    calc
      x^(2/3:ℝ)/x = x^(2/3:ℝ)/x^(1:ℝ) := by rw [Real.rpow_one]
      _ = x^(-1/3:ℝ) := by rw [← Real.rpow_sub hx0]; congr 1 <;> ring
  calc
    (κ*ε^(2/3:ℝ))*x^(-1/3:ℝ)*E = κ*(ε*x)^(2/3:ℝ)/x*E := by
      rw [Real.mul_rpow hε.le hx0.le, ← hxp]
      ring
    _ ≤ _ := by
      unfold m
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA hκ) hx0.le) hE

/-- The exact adaptive matter square multiplier w M² is bounded on all
occupation energies and volumes. -/
theorem original_w_m_sq_bounded (κ ε : ℝ)
    (hκ : 0 ≤ κ) (hε : 0 < ε) (hε' : ε ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x E : ℝ, 1 ≤ x → 0 ≤ E → w x E * m κ ε x E^2 ≤ C := by
  obtain ⟨D,hD,hlog⟩ := log_power_inverse_bound 1 (2/3) (by decide) (by norm_num) (by norm_num)
  let A : ℝ := κ*2^(2/3:ℝ)
  have hA : 0 ≤ A := mul_nonneg hκ (Real.rpow_nonneg (by norm_num) _)
  refine ⟨A^2*D, mul_nonneg (sq_nonneg _) hD.le, ?_⟩
  intro x E hx hE
  have hp := t_pos (zero_lt_one.trans_le hx) hE
  have hm0 := m_nonneg κ ε x E hκ hε hx hE
  have hm := actual_m_upper κ ε x E hκ hε hε' hx hE
  have hw := (actual_w_g_bounds x E hx hE).1
  have he : ((t x E)^(-1/3:ℝ))^2 = (t x E)^(-2/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le,
      show (-1/3:ℝ)*((2:ℕ):ℝ)=(-2/3:ℝ) by norm_num]
  have hl : w x E*(t x E)^(-2/3:ℝ) ≤ D := by
    have h := hlog (t x E) hp
    rw [pow_one,show (-(2/3):ℝ)=(-2/3:ℝ) by ring] at h
    exact h
  calc
    w x E*m κ ε x E^2 ≤ w x E*(A*(t x E)^(-1/3:ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hm 2) hw
    _ = A^2*(w x E*(t x E)^(-2/3:ℝ)) := by rw [mul_pow,he]; ring
    _ ≤ A^2*D := mul_le_mul_of_nonneg_left hl (sq_nonneg _)

/-- Exact low t implication E≥1 (large occupation), used on δ≤1/8. -/
theorem actual_small_t_energy (x E δ : ℝ) (hx : 1 ≤ x) (hE : 0 ≤ E)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (ht : t x E < δ) : 1 ≤ E := by
  by_contra h
  have hE' : E < 1 := lt_of_not_ge h
  have hD : (1+E)^3 ≤ 8 := by
    have hh := pow_le_pow_left₀ (by linarith : 0≤1+E) (show 1+E≤2 by linarith) 3
    norm_num at hh
    exact hh
  have hD0 : 0 < (1+E)^3 := by positivity
  unfold t at ht
  have hh := (div_lt_iff₀ hD0).mp ht
  have hmul : δ*(1+E)^3 ≤ (1/8:ℝ)*8 :=
    mul_le_mul hδ' hD hD0.le (by norm_num)
  linarith

/-- The source low-t region really has M≥c δ^(-1/3), c from original
triad constant and semilattice origin. -/
theorem actual_small_t_matter_lower (κ ε x E δ : ℝ)
    (hκ : 0 < κ) (hε : 0 < ε) (hε' : ε ≤ 2) (hx : 1 ≤ x) (hE : 0 ≤ E)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (ht : t x E < δ) :
    (κ*ε^(2/3:ℝ)/2)*δ^(-1/3:ℝ) ≤ m κ ε x E := by
  have hx0 := zero_lt_one.trans_le hx
  have hE1 := actual_small_t_energy x E δ hx hE hδ hδ' ht
  have hK : 0 ≤ κ*ε^(2/3:ℝ) := mul_nonneg hκ.le (Real.rpow_nonneg hε.le _)
  have hKt : 0 ≤ (κ*ε^(2/3:ℝ))/2 := by positivity
  have hp := t_pos hx0 hE
  calc
    (κ*ε^(2/3:ℝ)/2)*δ^(-1/3:ℝ) ≤ (κ*ε^(2/3:ℝ)/2)*(t x E)^(-1/3:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp ht.le (by norm_num)) hKt
    _ = (κ*ε^(2/3:ℝ))*x^(-1/3:ℝ)*((1+E)/2) := by rw [actual_t_inverse_third x E hx0 hE]; ring
    _ ≤ (κ*ε^(2/3:ℝ))*x^(-1/3:ℝ)*E :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK (Real.rpow_nonneg hx0.le _))
    _ ≤ _ := actual_m_lower κ ε x E hκ.le hε hε' hx hE

abbrev VolumeFock := lp (fun _ : ℕ × Occ => ℂ) 2
noncomputable def Mweight (κ ε : ℝ) (p : ℕ × Occ) : ℝ := m κ ε (x p.1) (energy p.2)
noncomputable def bad (δ : ℝ) (p : ℕ × Occ) : Prop := t (x p.1) (energy p.2)<δ

/-- Actual diagonal spectral multiplier Bδ on the full coupled
volume-occupation space. -/
noncomputable def badRow (δ : ℝ) (f : VolumeFock) (p : ℕ × Occ) : ℂ := by
  classical
  exact if bad δ p then f p else 0

theorem volumeFock_square_summable (f : VolumeFock) :
    Summable (fun p : ℕ × Occ => ‖f p‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (lp.memℓp f).summable (by norm_num)

noncomputable def badProjection (δ : ℝ) (f : VolumeFock) : VolumeFock := by
  classical
  refine ⟨badRow δ f,memℓp_gen ?_⟩
  have h : ∀ p : ℕ × Occ, ‖badRow δ f p‖^2 ≤ ‖f p‖^2 := by
    intro p
    unfold badRow
    split <;> simp [sq_nonneg]
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    (volumeFock_square_summable f).of_nonneg_of_le (fun p => sq_nonneg _) h

/-- The actual high Fock/low relative-volume region on a state in the
matter graph is small with the exact δ-dependent spectral bound.
This is the P-independent statewise input for the original spectral-band
Mourre current estimate. -/
theorem actual_bad_projection_sq_bound (κ ε δ : ℝ) (f : VolumeFock)
    (hκ : 0 < κ) (hε : 0 < ε) (hε' : ε ≤ 2) (hδ : 0 < δ) (hδ' : δ ≤ 1/8)
    (hM : Summable (fun p : ℕ × Occ => (Mweight κ ε p)^2*‖f p‖^2)) :
    let L := (κ*ε^(2/3:ℝ)/2)*δ^(-1/3:ℝ)
    ‖badProjection δ f‖^2 ≤ (1/L^2)*(∑' p : ℕ × Occ, (Mweight κ ε p)^2*‖f p‖^2) := by
  classical
  let L := (κ*ε^(2/3:ℝ)/2)*δ^(-1/3:ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  have hpoint : ∀ p : ℕ × Occ, ‖badRow δ f p‖^2 ≤
      (1/L^2)*((Mweight κ ε p)^2*‖f p‖^2) := by
    intro p
    by_cases hp : bad δ p
    · rw [badRow,if_pos hp]
      have hm : L ≤ Mweight κ ε p :=
        actual_small_t_matter_lower κ ε (x p.1) (energy p.2) δ hκ hε hε'
          (x_one_le _) (energy_nonneg _) hδ hδ' hp
      have hsq := pow_le_pow_left₀ hL.le hm 2
      rw [one_div, inv_mul_eq_div]
      apply (le_div_iff₀ (sq_pos_of_pos hL)).2
      nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖f p‖)]
    · rw [badRow, if_neg hp, norm_zero, zero_pow (by decide : (2:ℕ)≠0)]
      positivity
  have hbad : Summable (fun p : ℕ × Occ => ‖badRow δ f p‖^2) :=
    volumeFock_square_summable (badProjection δ f)
  have hs := hM.mul_left (1/L^2)
  have hsum := hbad.tsum_le_tsum hpoint hs
  have hn : ‖badProjection δ f‖^2 = ∑' p : ℕ × Occ, ‖badRow δ f p‖^2 := by
    calc
      ‖badProjection δ f‖^2 = ∑' p : ℕ × Occ, ‖(badProjection δ f) p‖^2 := by
        simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
          lp.norm_rpow_eq_tsum (p := (2:ℝ≥0∞)) (by norm_num) (badProjection δ f)
      _ = _ := rfl
  change ‖badProjection δ f‖^2 ≤ (1/L^2)*_
  rw [hn,← tsum_mul_left]
  exact hsum

#print axioms actual_m_lower
#print axioms original_w_m_sq_bounded
#print axioms actual_small_t_matter_lower
#print axioms actual_bad_projection_sq_bound
end LQG.Phenomenology.GowdyAdaptiveMatterRepair
