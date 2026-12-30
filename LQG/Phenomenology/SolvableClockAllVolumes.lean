import LQG.Phenomenology.SolvableClockVolumeCore

/-! # Exact threshold coefficient of every fixed volume
Momentum-squared and the ordered density have different zero-energy
volume profiles. Here the scalar-clock generator is reconstructed from
its own three-term recurrence, with the boundary equation at ν=4λ. -/
namespace LQG.Phenomenology.ClockReturn.Site
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityWeyl LQG.Phenomenology.DensityVolume
open Real Polynomial Finset
noncomputable section

def threshold (n:ℕ):ℝ:=oddSum n/siteWeight n

theorem forward (n:ℕ):off n*threshold (n+1)=siteWeight n*edge (n+1)*oddSum (n+1):=by
  unfold off threshold;field_simp [(weight_pos (n+1)).ne']

theorem backward (n:ℕ):off n*threshold n=siteWeight (n+1)*edge (n+1)*oddSum n:=by
  unfold off threshold;field_simp [(weight_pos n).ne']

theorem central (n:ℕ):diag n*threshold n=siteWeight n*(2*((n:ℝ)+1)*oddSum n):=by
  rw [show diag n=2*((n:ℝ)+1)*siteWeight n^2 by rw [real_weight_square];unfold diag;push_cast;ring]
  unfold threshold;field_simp [(weight_pos n).ne']

theorem initial_value:threshold 0=1 ∧ off 0*threshold 1=diag 0:=by
  constructor
  · norm_num [threshold,oddSum,siteWeight]
  · rw [forward];norm_num [siteWeight,edge,diag,oddSum,sum_range_succ]

theorem zero_recurrence (n:ℕ):
    off (n+1)*threshold (n+2)=diag (n+1)*threshold (n+1)-off n*threshold n:=by
  rw [forward,central,backward]
  have h:=odd_flux (n+1);push_cast at h
  unfold edge;push_cast
  linear_combination siteWeight (n+1)*(h-odd_flux n)

theorem verified_threshold (n:ℕ):(statePoly n).eval 0=threshold n:=by
  induction n using Nat.twoStepInduction with
  | zero=>simp [statePoly,initial_value.1]
  | one=>
    simp only [statePoly,eval_mul,eval_C,eval_sub,eval_X,sub_zero]
    rw [←initial_value.2,inv_mul_cancel_left₀ (off_pos _).ne']
  | more n ih ih'=>
    simp only [statePoly,eval_mul,eval_C,eval_sub,eval_X,sub_zero,ih,ih']
    rw [←zero_recurrence,inv_mul_cancel_left₀ (off_pos _).ne']

theorem threshold_positive (n:ℕ):0<threshold n:=by
  unfold threshold;apply div_pos _ (weight_pos n)
  induction n with
  | zero=>norm_num [oddSum]
  | succ n ih=>
    rw [oddSum,sum_range_succ]
    exact add_pos ih (by positivity)

theorem mode_from_first (x:ℝ)(u:Core)(h:theta u=x • u)(n:ℕ):u n=(statePoly n).eval x*u 0:=by
  induction n using Nat.twoStepInduction with
  | zero=>simp [statePoly]
  | one=>
    have hx:=congrFun h 0;change diag 0*u 0-off 0*u 1=x*u 0 at hx
    simp only [statePoly,eval_mul,eval_C,eval_sub,eval_X]
    field_simp [(off_pos 0).ne'];linear_combination -hx
  | more n ih ih'=>
    have hx:=congrFun h (n+1)
    change diag (n+1)*u (n+1)-off (n+1)*u (n+2)-off n*u n=x*u (n+1) at hx
    simp only [statePoly,eval_mul,eval_C,eval_sub,eval_X]
    field_simp [(off_pos (n+1)).ne'];rw [ih,ih'] at hx
    linear_combination -hx

end
end LQG.Phenomenology.ClockReturn.Site
#print axioms LQG.Phenomenology.ClockReturn.Site.verified_threshold
#print axioms LQG.Phenomenology.ClockReturn.Site.mode_from_first
