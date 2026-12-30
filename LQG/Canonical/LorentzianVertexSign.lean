import LQG.Canonical.LorentzianVertex
import LQG.Geometry.HingeDeficit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.Real.Pi.Bounds
/-! Exact sign classification for every common positive *integer* λ
of the all-wedge four-half-spin curvature correction.  This varies
the cellular regularization, not the metric signature or the state. -/
namespace LQG.Canonical.WedgeDynamics
noncomputable section
open LQG.Geometry.HalfSpinAngles
def opening:ℝ:=Real.pi-Real.arccos (1/3)
theorem lower_asin : (339/1000:ℝ)<Real.arcsin (1/3):=by
  let b:ℝ:=339/1000
  have hb:0<b:=by norm_num [b]
  have hh:Real.sin b<1/3:=lt_trans (Real.sin_lt_sub_cube_add_pow_five hb) (by norm_num [b])
  have h:=Real.arcsin_lt_arcsin (Real.neg_one_le_sin b) hh (by norm_num)
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by dsimp [b];linarith [Real.pi_gt_d2])] at h
  exact h
theorem opening_bounds:Real.pi/2+339/1000<opening ∧ opening<2*Real.pi/3:=by
  constructor
  · rw [opening,Real.arccos_eq_pi_div_two_sub_arcsin];linarith [lower_asin]
  · have h:=LQG.Geometry.HingeDeficit.theta_bounds.1;unfold theta at h;unfold opening;linarith
theorem crossover:8*opening<2*Real.pi*(1+Real.sqrt 3) ∧
    2*Real.pi*(1+Real.sqrt 3)<9*opening:=by
  have hr:0≤Real.sqrt 3:=Real.sqrt_nonneg _
  have hsq:Real.sqrt 3^2=3:=Real.sq_sqrt (by norm_num)
  have hl:(5/3:ℝ)<Real.sqrt 3:=by nlinarith
  have hu:Real.sqrt 3<(26/15:ℝ):=by nlinarith
  have hp:=Real.pi_pos
  obtain ⟨a,b⟩:=opening_bounds
  constructor
  · nlinarith [mul_pos hp (sub_pos.mpr hl)]
  · nlinarith [mul_pos hp (sub_pos.mpr hu),Real.pi_lt_d2]
theorem normalized_coefficient (t:ℝ) (ht:t≠0):
    t*coefficient t=3*(2*Real.pi*(1+Real.sqrt 3)-t*opening):=by
  unfold coefficient antisym symmVal opening
  field_simp [ht];ring
theorem incidence_sign (m:ℕ) (hm : 0 < m):
    (0 < coefficient m ↔ m ≤ 8) ∧ (coefficient m < 0 ↔ 9 ≤ m):=by
  have hpos:0<(m:ℝ):=by exact_mod_cast hm
  have od:0<opening:=by linarith [opening_bounds.1,Real.pi_pos]
  have h:=normalized_coefficient (m:ℝ) hpos.ne'
  by_cases ha:m≤8
  · have hr:(m:ℝ)≤8:=by exact_mod_cast ha
    have hs:0<coefficient m:=by
      apply pos_of_mul_pos_right (a:=(m:ℝ)) _ hpos.le
      rw [h];nlinarith [crossover.1,mul_nonneg (sub_nonneg.mpr hr) od.le]
    exact ⟨iff_of_true hs ha,iff_of_false hs.not_gt (by omega)⟩
  · have hg:9 ≤ m:=by omega
    have hr:(9:ℝ) ≤ m:=by exact_mod_cast hg
    have hs:coefficient m<0:=by
      apply neg_of_mul_neg_right (a:=(m:ℝ)) _ hpos.le
      rw [h];nlinarith [crossover.2,mul_nonneg (sub_nonneg.mpr hr) od.le]
    exact ⟨iff_of_false hs.not_gt ha,iff_of_true hs hg⟩
#print axioms crossover
#print axioms incidence_sign
end
end LQG.Canonical.WedgeDynamics
