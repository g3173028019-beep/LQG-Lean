import LQG.Phenomenology.SolvableClockRadialTransfer

/-! # Finite-coordinate formula underlying the full impulse volume profile
The variable y=tanh(s/2) parametrizes physical time without introducing
an approximating continuum evolution. Its polynomial derivatives supply
exact candidates for comparison with the lattice wave recurrence. -/
namespace LQG.Phenomenology.ClockReturn.Quadrature
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.DensityWeyl Real
noncomputable section

def rapid (s:ℝ):ℝ:=(1-exp (-s))/(1+exp (-s))
def drag (y:ℝ):ℝ:=(1-y^2)/2
def powSlope (n:ℕ)(y:ℝ):ℝ:=(n:ℝ)*y^(n-1)*drag y
def powAccel (n:ℕ)(y:ℝ):ℝ:=(n:ℝ)*(((n-1:ℕ):ℝ)*y^(n-1-1)*(drag y)^2 - y^(n-1)*y*drag y)
def profile (n:ℕ)(s:ℝ):ℝ:=2*siteWeight n*((rapid s)^(2*n+1)-(rapid s)^(2*n+3))

theorem rapid_tanh (s:ℝ):rapid s=tanh (s/2):=by
  let a:=exp (-(s/2))
  have h1:0<a:=exp_pos _
  have h:exp (-s)=a^2:=by unfold a;rw [sq,←Real.exp_add];congr 1;ring
  have h2:exp (s/2)*a=1:=by unfold a;rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [rapid,Real.tanh_eq,h];change (1-a^2)/(1+a^2)=(exp (s/2)-a)/(exp (s/2)+a)
  field_simp [show 1+a^2≠0 by positivity,show exp (s/2)+a≠0 by positivity]
  linear_combination (-(2*a))*h2

theorem rapid_deriv (s:ℝ):HasDerivAt rapid (drag (rapid s)) s:=by
  let q:=exp (-s);have h:1+q≠0:=by dsimp [q];positivity
  have dn:HasDerivAt (fun t:ℝ=>-t) (-1) s:=(hasDerivAt_id s).neg
  have dq:HasDerivAt (fun t:ℝ=>exp (-t)) (-q) s:=by simpa only [q,mul_neg_one] using dn.exp
  apply (((hasDerivAt_const s (1:ℝ)).sub dq).div ((hasDerivAt_const s (1:ℝ)).add dq) h).congr_deriv
  simp only [Pi.add_apply,Pi.sub_apply,rapid,drag];rw [show exp (-s)=q from rfl];field_simp [h];ring

theorem drag_deriv (s:ℝ):HasDerivAt (fun t=>drag (rapid t)) (-(rapid s)*drag (rapid s)) s:=by
  apply (((hasDerivAt_const s (1:ℝ)).sub ((rapid_deriv s).pow 2)).div_const 2).congr_deriv
  norm_num;ring

theorem power_deriv (n:ℕ)(s:ℝ):HasDerivAt (fun t=>rapid t^n) (powSlope n (rapid s)) s:=(rapid_deriv s).pow n

theorem power_second (n:ℕ)(s:ℝ):HasDerivAt (fun t=>powSlope n (rapid t)) (powAccel n (rapid s)) s:=by
  apply (((power_deriv (n-1) s).const_mul (n:ℝ)).mul (drag_deriv s)).congr_deriv
  unfold powSlope powAccel;ring

theorem profile_dd (n:ℕ)(s:ℝ):dd (profile n) s=
    2*siteWeight n*(powAccel (2*n+1) (rapid s)-powAccel (2*n+3) (rapid s)):=by
  have h:deriv (profile n)=fun t=>2*siteWeight n*(powSlope (2*n+1) (rapid t)-powSlope (2*n+3) (rapid t)):=by
    funext t;exact (((power_deriv (2*n+1) t).sub (power_deriv (2*n+3) t)).const_mul (2*siteWeight n)).deriv
  rw [dd,h];exact (((power_second (2*n+1) s).sub (power_second (2*n+3) s)).const_mul (2*siteWeight n)).deriv

end
end LQG.Phenomenology.ClockReturn.Quadrature
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.profile_dd
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.rapid_tanh
