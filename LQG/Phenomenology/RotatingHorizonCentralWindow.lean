import LQG.Phenomenology.RotatingHorizonFixedSpin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Angular diffusion before a level wall is encountered
The positive ballot count involves the shifted binomial coefficient
C(2m,m−s). At s~sqrt(m), neither fixed angular spin nor fixed extensive
polarization captures the correct entropy. Bound the remainder in its
logarithmic ratio to C(2m,m), with an explicit uniform cubic error. -/
namespace LQG.Phenomenology.Horizon.Rotation
open LQG.Phenomenology.Horizon
open Real Filter
open scoped Topology
noncomputable section

def binBias (m s:ℕ):ℝ:=((2*m).choose (m-s):ℝ)/(m.centralBinom:ℝ)
def residual (m s:ℕ):ℝ:=Real.log (binBias m s)+(s:ℝ)^2/m

theorem bin_bias_pos (m s:ℕ):0<binBias m s:=by
  unfold binBias;exact div_pos (by exact_mod_cast Nat.choose_pos (by omega : m-s≤2*m)) (by exact_mod_cast Nat.centralBinom_pos m)

theorem log_small {x:ℝ}(hx:|x|≤1/2):|Real.log (1-x)+x|≤2*x^2:=by
  have h:=Real.abs_log_sub_add_sum_range_le (show |x|<1 by linarith) 1
  norm_num [add_comm x] at h
  calc _≤|x|^2/(1-|x|):=by simpa only [sq_abs,add_comm] using h
       _≤2*x^2:=by rw [sq_abs];apply (div_le_iff₀ (by linarith)).mpr;nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg x)]

theorem shifted_step {m s:ℕ}(hs:s<m):
    binBias m (s+1)=binBias m s*((m:ℝ)-s)/((m:ℝ)+s+1):=by
  have H:=Nat.choose_succ_right_eq (2*m) (m-(s+1))
  rw [show m-(s+1)+1=m-s by omega,show 2*m-(m-(s+1))=m+s+1 by omega] at H
  have H':((2*m).choose (m-s):ℝ)*((m:ℝ)-s)=((2*m).choose (m-(s+1)):ℝ)*((m:ℝ)+s+1):=by
    rw [←Nat.cast_sub (by omega : s≤m)];exact_mod_cast H
  unfold binBias
  field_simp [show (m.centralBinom:ℝ)≠0 by exact_mod_cast (Nat.centralBinom_pos m).ne']
  linear_combination -H'

theorem log_step {m s:ℕ}(hs:s<m):
    Real.log (binBias m (s+1))=Real.log (binBias m s)+Real.log (1-(s:ℝ)/m)-Real.log (1+((s:ℝ)+1)/m):=by
  have hm:0<(m:ℝ):=by exact_mod_cast Nat.zero_lt_of_lt hs
  have hms:0<(m:ℝ)-s:=sub_pos.mpr (by exact_mod_cast hs)
  rw [shifted_step hs,Real.log_div (by positivity [bin_bias_pos m s]) (by positivity),Real.log_mul (bin_bias_pos _ _).ne' hms.ne']
  rw [show 1-(s:ℝ)/m=((m:ℝ)-s)/m by field_simp,show 1+((s:ℝ)+1)/m=((m:ℝ)+s+1)/m by field_simp <;> ring,
     Real.log_div hms.ne' hm.ne',Real.log_div (by positivity) hm.ne'];ring

theorem bias_error (m s:ℕ)(hs:2*s≤m):|residual m s|≤4*(s:ℝ)^3/m^2:=by
  induction s with
  | zero=>simp [residual,binBias,show (m.centralBinom:ℝ)≠0 by exact_mod_cast (Nat.centralBinom_pos m).ne',Nat.centralBinom]
  | succ s ih=>
    have hi:=ih (by omega)
    have hm:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
    have hsr:2*((s:ℝ)+1)≤m:=by exact_mod_cast hs
    have h₁:=log_small (x:=(s:ℝ)/m) (by rw [abs_of_nonneg (by positivity)];apply (div_le_iff₀ hm).mpr;linarith)
    have h₂:=log_small (x:=-(((s:ℝ)+1)/m)) (by rw [abs_neg,abs_of_nonneg (by positivity)];apply (div_le_iff₀ hm).mpr;linarith)
    simp only [sub_neg_eq_add,neg_sq] at h₂
    have he:residual m (s+1)=residual m s+(Real.log (1-(s:ℝ)/m)+(s:ℝ)/m)-
          (Real.log (1+((s:ℝ)+1)/m)-((s:ℝ)+1)/m):=by
      unfold residual;rw [log_step (by omega)];push_cast;ring
    rw [he];push_cast
    have hh:|residual m s+(Real.log (1-(s:ℝ)/m)+(s:ℝ)/m)-(Real.log (1+((s:ℝ)+1)/m)-((s:ℝ)+1)/m)|≤
      |residual m s|+|Real.log (1-(s:ℝ)/m)+(s:ℝ)/m|+|Real.log (1+((s:ℝ)+1)/m)-((s:ℝ)+1)/m|:=(abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    apply hh.trans;apply (add_le_add (add_le_add hi h₁) h₂).trans
    field_simp [hm.ne'];nlinarith only [sq_nonneg (s:ℝ),show 0≤(s:ℝ) by positivity]

end
end LQG.Phenomenology.Horizon.Rotation
#print axioms LQG.Phenomenology.Horizon.Rotation.bias_error
