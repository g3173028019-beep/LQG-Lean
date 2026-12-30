import LQG.Phenomenology.HorizonCanonicalAbscissa
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Unique real pressure threshold and separation of nonleading modes
At a fixed level k≥2 the sum over area-weighted SU(2)_k punctures has one
positive critical inverse area. The spin-half term separates the Perron
mode from *every distinct mode* on the positive real axis. Finite,
fixed k is essential; this proof does not exchange limits k,A→∞.
-/
namespace LQG.Phenomenology.Horizon.AllSpin
open LQG.Phenomenology.Horizon Filter Topology Real
open scoped BigOperators
noncomputable section

def pressure (k : ℕ) (u : ℝ) (d : ℕ) (β : ℝ) := eigenColor k (boltzmann u β) d

def energyWeight (k : ℕ) (u : ℝ) (d : ℕ) (β : ℝ) :=
  ∑j ∈ Finset.range k, colorArea u (j+1)*boltzmann u β (j+1)*character k d (j+1)

theorem cArea_pos {u : ℝ} (hu : 0<u) (j : ℕ) : 0<colorArea u (j+1) := by
  unfold colorArea; positivity

theorem char_ground_pos {k a : ℕ} (ha : a≤k) : 0<character k 0 a :=
  div_pos (ground_mode ha) (mode_sine_pos (Nat.zero_le _))

theorem pressure_deriv (k : ℕ) (u : ℝ) (d : ℕ) (β : ℝ) :
    HasDerivAt (pressure k u d) (-energyWeight k u d β) β := by
  unfold pressure eigenColor energyWeight
  rw [←Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro j _
  have h:=((((hasDerivAt_id β).neg.mul_const (colorArea u (j+1))).exp).mul_const
    (character k d (j+1)))
  apply h.congr_deriv
  change (exp (-β*colorArea u (j+1))*(-1*colorArea u (j+1))*character k d (j+1))=
    -(colorArea u (j+1)*exp (-β*colorArea u (j+1))*character k d (j+1))
  ring

theorem energy_pos {k : ℕ} (hk : 0<k) {u : ℝ} (hu : 0<u) (β : ℝ) :
    0<energyWeight k u 0 β := by
  apply Finset.sum_pos
  · intro j hj
    have h:=Finset.mem_range.mp hj
    exact mul_pos (mul_pos (cArea_pos hu _) (exp_pos _)) (char_ground_pos (by omega))
  · exact ⟨0,Finset.mem_range.mpr hk⟩

theorem pressure_strict {k : ℕ} (hk : 0<k) {u : ℝ} (hu : 0<u) :
    StrictAnti (pressure k u 0) := strictAnti_of_deriv_neg fun β=>by
  rw [(pressure_deriv k u 0 β).deriv];exact neg_lt_zero.mpr (energy_pos hk hu β)

theorem pressure_cold (k : ℕ) {u : ℝ} (hu : 0<u) (d : ℕ) :
    Tendsto (pressure k u d) atTop (𝓝 0) := by
  have h (j : ℕ) : Tendsto (fun β:ℝ=>boltzmann u β (j+1)*character k d (j+1)) atTop (𝓝 0) := by
    have hh : Tendsto (fun β:ℝ=> -β*colorArea u (j+1)) atTop atBot :=
      (tendsto_neg_atTop_atBot.atBot_mul_const (cArea_pos hu _))
    simpa [boltzmann] using (tendsto_exp_atBot.comp hh).mul_const (character k d (j+1))
  unfold pressure eigenColor
  simpa using tendsto_finsetSum (Finset.range k) (fun j _=>h j)

theorem char_half {k d : ℕ} (hd : d≤k) : character k d 1=2*cos (phase k (d+1)) := by
  unfold character mode
  simp only [Nat.cast_one]
  rw [show (1:ℝ)+1=2 by norm_num,sin_two_mul]
  field_simp [(mode_sine_pos hd).ne']

theorem mode_strict {k d : ℕ} (hk : 0<k) (h0 : 0<d) (hd : d≤k) {w : ℕ→ℝ}
    (hw : ∀j,0<w j) : eigenColor k w d < eigenColor k w 0 := by
  unfold eigenColor
  apply Finset.sum_lt_sum
  · intro j hj
    have h:=Finset.mem_range.mp hj
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (character_bound (by omega) hd)) (hw _).le
  · refine ⟨0,Finset.mem_range.mpr hk,?_⟩
    rw [char_half hd,char_half (Nat.zero_le k)]
    have ⟨ha,_,hb⟩:=mode_angles hd
    have hh : phase k 1<phase k (d+1) := by
      unfold phase
      apply div_lt_div_of_pos_right _ (by positivity)
      apply mul_lt_mul_of_pos_right _ pi_pos
      exact_mod_cast (show 1<d+1 by omega)
    have hc:=cos_lt_cos_of_nonneg_of_le_pi ha.le (by linarith) hh
    exact mul_lt_mul_of_pos_left (by norm_num at *;linarith) (hw _)

theorem above_one_at_zero {k : ℕ} (hk : 2≤k) (u : ℝ) : 1<pressure k u 0 0 := by
  have hθ : phase k 1<Real.pi/3 := by
    unfold phase
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hk' : 2≤(k:ℝ) := by exact_mod_cast hk
    simp only [Nat.cast_one,one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hk' Real.pi_pos.le,Real.pi_pos]
  have hc:=cos_lt_cos_of_nonneg_of_le_pi ((mode_angles (k:=k) (d:=0) (by omega)).1.le)
    (show Real.pi/3≤Real.pi by linarith [pi_pos]) hθ
  rw [cos_pi_div_three] at hc
  have hh:=Finset.single_le_sum (f:=fun j=>boltzmann u 0 (j+1)*character k 0 (j+1))
    (s:=Finset.range k) (fun j hj=>mul_nonneg (exp_pos _).le (char_ground_pos
      (by have h:=Finset.mem_range.mp hj;omega)).le) (a:=0) (Finset.mem_range.mpr (by omega))
  apply lt_of_lt_of_le _ hh
  simp only [boltzmann,neg_zero,zero_mul,exp_zero,one_mul,zero_add,char_half (Nat.zero_le k)]
  linarith

theorem critical_exists_unique {k : ℕ} (hk : 2≤k) {u : ℝ} (hu : 0<u) :
    ∃! β : ℝ, 0<β ∧ pressure k u 0 β=1 := by
  have hhi:=above_one_at_zero hk u
  have hx:=((pressure_cold k hu 0).eventually_lt_const (show (0:ℝ)<1 by norm_num)).and
    (eventually_gt_atTop (0:ℝ))
  obtain ⟨b,hb,hb0⟩:=hx.exists
  have hc := (show Differentiable ℝ (pressure k u 0) from
    fun β=>(pressure_deriv _ _ _ _).differentiableAt).continuous
  obtain ⟨β,hβ,hf⟩:=intermediate_value_Icc' hb0.le hc.continuousOn
    (show (1:ℝ)∈Set.Icc (pressure k u 0 b) (pressure k u 0 0) from ⟨hb.le,hhi.le⟩)
  refine ⟨β,⟨lt_of_le_of_ne hβ.1 (by rintro rfl;linarith),hf⟩,?_⟩
  intro t ht
  exact (pressure_strict (by omega : 0<k) hu).injective (ht.2.trans hf.symm)

theorem converges_above_critical {k : ℕ} (hk : 0<k) {u β₀ β : ℝ} (hu : 0<u)
    (hβ₀ : pressure k u 0 β₀=1) :
    Summable (fun n=>atSize k (boltzmann u β) n 0) ↔ β₀<β := by
  rw [grand_converges_iff k (w:=boltzmann u β) (fun _=>(exp_pos _).le)]
  change pressure k u 0 β < 1 ↔ _
  rw [←hβ₀,(pressure_strict hk hu).lt_iff_gt]

end
end LQG.Phenomenology.Horizon.AllSpin

#print axioms LQG.Phenomenology.Horizon.AllSpin.critical_exists_unique
#print axioms LQG.Phenomenology.Horizon.AllSpin.converges_above_critical
