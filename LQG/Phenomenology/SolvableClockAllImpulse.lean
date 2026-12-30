import LQG.Phenomenology.SolvableClockRapidJet

/-! # Exact all-site, all-time sine propagator of the true sLQC generator
Write N=|ν|/(4λ)≥1. For initial velocity at N=1 and zero displacement,
the unapproximated volume profile is 2√N(1−y²)y^{2N−1}, y=tanh(s/2).
The whole spatial sequence is forced from the exact physical first row
and the three-term wave equation; no large-volume exchange of limits. -/
namespace LQG.Phenomenology.ClockReturn.Quadrature
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityWeyl LQG.Phenomenology.DensityVolume
open Real
noncomputable section

theorem forward_norm (n:ℕ)(x:ℝ):off n*(2*siteWeight (n+1)*x)=
    2*siteWeight n*((edge (n+1)*((n:ℝ)+2))*x):=by
  unfold off
  rw [show edge (n+1)*siteWeight n*siteWeight (n+1)*(2*siteWeight (n+1)*x)=2*siteWeight n*(edge (n+1)*siteWeight (n+1)^2*x) by ring,real_weight_square];push_cast;ring

theorem back_norm (n:ℕ)(x:ℝ):off n*(2*siteWeight n*x)=
    2*siteWeight (n+1)*((edge (n+1)*((n:ℝ)+1))*x):=by
  unfold off
  rw [show edge (n+1)*siteWeight n*siteWeight (n+1)*(2*siteWeight n*x)=2*siteWeight (n+1)*(edge (n+1)*siteWeight n^2*x) by ring,real_weight_square]

theorem profile_origin (s:ℝ):profile 0 s=sineProfile s:=by
  let q:=exp (-s);have h:1+q≠0:=by dsimp [q];positivity
  norm_num only [profile,Nat.mul_zero,Nat.zero_add,siteWeight,Nat.cast_one,Real.sqrt_one,mul_one,pow_one]
  change 2*((1-q)/(1+q)-((1-q)/(1+q))^3)=8*q*(1-q)/(1+q)^3
  field_simp [h];ring

theorem profile_first (s:ℝ):off 0*profile 1 s=dd (profile 0) s+diag 0*profile 0 s:=by
  rw [profile_dd];unfold profile;rw [forward_norm 0]
  norm_num [powAccel,drag,edge,diag];ring

theorem profile_next (n:ℕ)(s:ℝ):off (n+1)*profile (n+2) s=dd (profile (n+1)) s+
    diag (n+1)*profile (n+1) s-off n*profile n s:=by
  rw [profile_dd];unfold profile;rw [forward_norm (n+1),back_norm n]
  rw [show 2*(n+2)+1=2*n+5 by omega,show 2*(n+2)+3=2*n+7 by omega,
      show 2*(n+1)+1=2*n+3 by omega,show 2*(n+1)+3=2*n+5 by omega]
  unfold powAccel drag edge diag
  rw [show 2*n+3-1=2*n+2 by omega,show 2*n+2-1=2*n+1 by omega,
      show 2*n+5-1=2*n+4 by omega,show 2*n+4-1=2*n+3 by omega]
  push_cast;simp only [pow_add];ring

theorem impulse_all_volumes (n:ℕ):responseSite n=profile n:=by
  induction n using Nat.twoStepInduction with
  | zero=>funext s;rw [radial_origin,profile_origin]
  | one=>
    funext s;apply mul_left_cancel₀ (off_pos 0).ne'
    rw [radial_first,profile_first,show responseSite 0=profile 0 from funext fun r=>(radial_origin r).trans (profile_origin r).symm]
  | more n h₀ h₁=>
    funext s;apply mul_left_cancel₀ (off_pos (n+1)).ne'
    rw [radial_next,profile_next,h₀,h₁]

end
end LQG.Phenomenology.ClockReturn.Quadrature
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.impulse_all_volumes
