import LQG.Phenomenology.SolvableClockWDWRadialCorrection

/-! Phase-sensitive expansion of the actual front, controlled even in the
unbounded exponential tail. Gamma moments retain the phase of that tail. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.SpectralDomain Real Set MeasureTheory
open scoped Topology
noncomputable section

theorem imaginary_second (x:ℝ):
    ‖Complex.exp (Complex.I*(x:ℂ))-1-Complex.I*x‖≤2*x^2:=by
  have n:‖Complex.I*(x:ℂ)‖=|x|:=by simp [Complex.norm_real,Real.norm_eq_abs]
  by_cases h:|x|≤1
  · have b:=Complex.norm_exp_sub_one_sub_id_le (x:=Complex.I*x) (by simpa [n] using h)
    rw [n,sq_abs] at b;linarith [sq_nonneg x]
  · have t:=norm_sub_le (Complex.exp (Complex.I*(x:ℂ))-1) (Complex.I*(x:ℂ))
    have e:=Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x)
    rw [Real.norm_eq_abs] at e;rw [n] at t
    nlinarith only [t,e,mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg x),sq_abs x]

theorem correction_cell {y:ℝ}(hy:0<y)(k:ℝ):
    ‖branch (radialDelay y) k-1-Complex.I*k*(y^2/3:ℝ)‖≤(2*k^2/9+|k|/6)*y^4:=by
  let D:=radialDelay y
  have hb:=radialDelay_range hy;have he:=radialDelay_fourth hy
  have E:branch D k=Complex.exp (Complex.I*((k*D:ℝ):ℂ)):=by unfold branch;push_cast;ring_nf
  let z:=Complex.I*((k*D:ℝ):ℂ)
  have r:‖branch D k-1-z‖≤2*(k*D)^2:=by rw [E];exact imaginary_second _
  have u:z-Complex.I*k*(y^2/3:ℝ)=Complex.I*(k:ℂ)*((D-y^2/3:ℝ):ℂ):=by unfold z;push_cast;ring
  have a:‖z-Complex.I*k*(y^2/3:ℝ)‖≤|k| *(y^4/6):=by
    rw [u,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg he.1]
    exact mul_le_mul_of_nonneg_left he.2 (abs_nonneg k)
  have q:‖branch D k-1-Complex.I*k*(y^2/3:ℝ)‖≤‖branch D k-1-z‖+‖z-Complex.I*k*(y^2/3:ℝ)‖:=norm_sub_le_norm_sub_add_norm_sub _ z _
  have t:D^2≤(y^2/3)^2:=pow_le_pow_left₀ hb.1 hb.2 2
  nlinarith only [q,r,a,mul_le_mul_of_nonneg_left t (sq_nonneg k)]

theorem gamma_moment(d:ℕ)(k:ℝ):
    (∫v in Ioi (0:ℝ),((v^d*exp (-v):ℝ):ℂ)*branch (-log v) k)=
      Complex.Gamma ((d:ℂ)+1-Complex.I*k):=by
  rw [Complex.Gamma_eq_integral (by simp [Complex.mul_re];positivity),Complex.GammaIntegral]
  apply setIntegral_congr_fun measurableSet_Ioi;intro v hv;dsimp only
  have v0:(v:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hv.ne'
  rw [show (d:ℂ)+1-Complex.I*k-1=(d:ℂ)+(-Complex.I*k) by ring,Complex.cpow_add _ _ v0,Complex.cpow_natCast,Complex.cpow_def_of_ne_zero v0,←Complex.ofReal_log hv.le]
  unfold branch;push_cast;ring_nf

theorem weighted_phase_int(d:ℕ)(k:ℝ):
    IntegrableOn (fun v:ℝ=>((v^d*exp (-v):ℝ):ℂ)*branch (-log v) k) (Ioi 0):=by
  apply (exponential_moment d).1.mono' (by apply Measurable.aestronglyMeasurable;unfold branch;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv;change 0<v at hv
  rw [norm_mul,LQG.Phenomenology.SolvableProb.unit_branch,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.correction_cell
#print axioms LQG.Phenomenology.ClockReturn.WDW.gamma_moment
