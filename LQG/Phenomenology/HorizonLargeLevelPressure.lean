import LQG.Phenomenology.HorizonMicrocanonicalCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Controlled large-level limit of the all-spin horizon pressure
For fixed positive inverse-area β the finite integrability wall k can
be removed in the pressure only after controlling *all* growing spin
labels. The bound below is a summable color-degeneracy times a true
area Boltzmann tail. It does not exchange a microcanonical A→∞ limit
or its logarithmic correction with k→∞.
-/
namespace LQG.Phenomenology.Horizon.AllSpin
open LQG.Phenomenology.Horizon Real Filter Topology
open scoped BigOperators
noncomputable section

theorem sin_nat_bound (θ : ℝ) (n : ℕ) :
    |sin ((n:ℝ)*θ)|≤(n:ℝ)*|sin θ| := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add]
    calc
      _ ≤ |sin ((n:ℝ)*θ)*cos θ|+|cos ((n:ℝ)*θ)*sin θ| := abs_add_le _ _
      _ ≤ |sin ((n:ℝ)*θ)| *1+1*|sin θ| := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩) (abs_nonneg _))
      _ ≤ _ := by linarith

theorem qdim_linear_bound (k a : ℕ) : |character k 0 a|≤(a:ℝ)+1 := by
  have h0:=mode_sine_pos (k:=k) (d:=0) (by omega)
  unfold character mode;rw [abs_div,abs_of_pos h0,div_le_iff₀ h0]
  simpa [abs_of_pos h0] using sin_nat_bound (phase k 1) (a+1)

theorem phase_to_zero : Tendsto (fun k:ℕ=>phase k 1) atTop (𝓝 0) := by
  simpa [phase,Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat Real.pi).comp (tendsto_add_atTop_nat 2)

theorem qdim_limit (a : ℕ) : Tendsto (fun k=>character k 0 a) atTop (𝓝 ((a:ℝ)+1)) := by
  have h0 : Tendsto (fun k=>sinc (phase k 1)) atTop (𝓝 1):=by
    simpa [Function.comp_def] using (continuous_sinc.tendsto 0).comp phase_to_zero
  have h1 : Tendsto (fun k=>sinc (((a:ℝ)+1)*phase k 1)) atTop (𝓝 1):=by
    have hθ : Tendsto (fun k=>((a:ℝ)+1)*phase k 1) atTop (𝓝 0):=by simpa using phase_to_zero.const_mul ((a:ℝ)+1)
    simpa [Function.comp_def] using (continuous_sinc.tendsto 0).comp hθ
  have hx:= (h1.const_mul ((a:ℝ)+1)).div h0 (by norm_num)
  simp only [mul_one,div_one] at hx
  apply hx.congr'
  filter_upwards with k
  have hθ : 0<phase k 1:= (mode_angles (k:=k) (d:=0) (by omega)).1
  simp only [Pi.div_apply,character,mode,Nat.zero_add,sinc_of_ne_zero hθ.ne',
    sinc_of_ne_zero (show ((a:ℝ)+1)*phase k 1≠0 by positivity)]
  field_simp [hθ.ne',show (a:ℝ)+1 ≠ 0 by positivity]

def classicalTerm (u β : ℝ) (j : ℕ) :=
  boltzmann u β (j+1)*((j:ℝ)+2)
def classicalPressure (u β : ℝ) := ∑'j:ℕ,classicalTerm u β j

def truncTerm (k : ℕ) (u β : ℝ) (j : ℕ) :=
  if j<k then boltzmann u β (j+1)*character k 0 (j+1) else 0

theorem trunc_tsum (k : ℕ) (u β : ℝ) :
    (∑'j:ℕ,truncTerm k u β j)=pressure k u 0 β := by
  rw [tsum_eq_sum (s:=Finset.range k) (fun j hj=>by simp [truncTerm,show ¬j<k by simpa using hj])]
  exact Finset.sum_congr rfl fun j hj=>by simp [truncTerm,Finset.mem_range.mp hj]

theorem single_area_mass {u : ℝ} (hu : 0<u) (j : ℕ) : u*(j:ℝ)≤colorArea u (j+1) := by
  unfold colorArea
  apply mul_le_mul_of_nonneg_left _ hu.le
  apply le_sqrt_of_sq_le
  push_cast
  nlinarith [Nat.cast_nonneg j (α:=ℝ)]

def geometricBound (u β : ℝ) (j : ℕ) := ((j:ℝ)+2)*exp (-β*u)^j

theorem geometric_summable {u β : ℝ} (hu : 0<u) (hb : 0<β) : Summable (geometricBound u β) := by
  let r:=exp (-β*u)
  have hr : ‖r‖<1:=by dsimp [r];rw [abs_of_pos (exp_pos _),exp_lt_one_iff];nlinarith [mul_pos hu hb]
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h0 := (summable_geometric_of_norm_lt_one hr).mul_left (2:ℝ)
  unfold geometricBound
  simpa [add_mul,r] using h1.add h0

theorem boltzmann_bound {u β : ℝ} (hu : 0<u) (hb : 0<β) (j : ℕ) :
    boltzmann u β (j+1) ≤ exp (-β*u)^j := by
  unfold boltzmann
  rw [←Real.exp_natCast_mul,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (single_area_mass hu j) hb.le]

theorem term_bound {k : ℕ} {u β : ℝ} (hu : 0<u) (hb : 0<β) (j : ℕ) :
    ‖truncTerm k u β j‖≤geometricBound u β j := by
  unfold truncTerm geometricBound
  split_ifs with hk
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<boltzmann u β (j+1) from exp_pos _),mul_comm _ (exp _^_)]
    apply mul_le_mul (boltzmann_bound hu hb j) _ (abs_nonneg _) (by positivity)
    convert qdim_linear_bound k (j+1) using 1 <;> push_cast <;> ring
  · rw [norm_zero];positivity

/-- The leading all-spin pressure converges, with no uniform-in-spin
Taylor expansion of sin((a+1)θ) used at the fusion cutoff. -/
theorem finite_level_pressure_limit {u β : ℝ} (hu : 0<u) (hb : 0<β) :
    Tendsto (fun k:ℕ=>pressure k u 0 β) atTop (𝓝 (classicalPressure u β)) := by
  have h (j : ℕ) : Tendsto (fun k=>truncTerm k u β j) atTop (𝓝 (classicalTerm u β j)) := by
    apply Tendsto.congr' (f₁:=fun k=>boltzmann u β (j+1)*character k 0 (j+1))
    · filter_upwards [eventually_gt_atTop j] with k hk;simp [truncTerm,hk]
    · norm_num [classicalTerm,add_assoc] at *; simpa [classicalTerm,add_assoc,show (1:ℝ)+1=2 by norm_num] using (qdim_limit (j+1)).const_mul (boltzmann u β (j+1))
  have hx:=tendsto_tsum_of_dominated_convergence (geometric_summable hu hb) h
    (Eventually.of_forall (fun k j=>term_bound (k:=k) hu hb j))
  simpa [trunc_tsum,classicalPressure] using hx

end
end LQG.Phenomenology.Horizon.AllSpin

#print axioms LQG.Phenomenology.Horizon.AllSpin.finite_level_pressure_limit
