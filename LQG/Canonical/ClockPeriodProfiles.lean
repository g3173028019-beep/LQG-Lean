import LQG.Canonical.ClockMatterElimination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Periodic profiles for a noncompact real scalar clock on a flat
three-torus. Its local gradient has a nonzero period in the x¹-cycle.
The lapse branch is uniformly time dominated, not singular. -/
namespace LQG.Canonical.ClockPeriod
noncomputable section
open MeasureTheory
def longitudinal (x:ℝ):ℝ:=2+Real.sin x/32
def clock (x:ℝ):ℝ:=1/(2+Real.cos x)
def slope (x:ℝ):ℝ:=(2+Real.cos x)*Real.cos x/16
def transverse (x:ℝ):ℝ:=(longitudinal x^2+clock x^2+slope x^2)/(4*longitudinal x)
def primitive (x:ℝ):ℝ:=(2*Real.sin x+x/2+Real.sin (2*x)/4)/16
theorem denom (x:ℝ):0<2+Real.cos x:=by linarith [Real.neg_one_le_cos x]
theorem lp (x:ℝ):0<longitudinal x:=by unfold longitudinal;linarith [Real.neg_one_le_sin x]
theorem positive (x:ℝ):0<clock x:=one_div_pos.mpr (denom x)
theorem time (x:ℝ):(slope x)^2<(clock x)^2:=by
  have h1:|2+Real.cos x|≤3:=by rw [abs_of_pos (denom x)];linarith [Real.cos_le_one x]
  have h2:|Real.cos x|≤1:=abs_le.mpr ⟨Real.neg_one_le_cos x,Real.cos_le_one x⟩
  have h3:|slope x|≤3/16:=by unfold slope;rw [abs_div,abs_mul,abs_of_pos (by norm_num:0<(16:ℝ))];nlinarith [mul_le_mul h1 h2 (abs_nonneg _) (by norm_num:0≤(3:ℝ))]
  have l:1/3≤clock x:=by unfold clock;rw [le_div_iff₀ (denom x)];linarith [Real.cos_le_one x]
  have e:=mul_self_lt_mul_self (abs_nonneg (slope x)) (show |slope x|<clock x by linarith)
  simpa only [sq,abs_mul_abs_self] using e
theorem deriv_long (x:ℝ):HasDerivAt longitudinal (Real.cos x/32) x:=((Real.hasDerivAt_sin x).div_const 32).const_add 2
theorem transverse_reg:ContDiff ℝ 2 transverse:=by
  have l:ContDiff ℝ 2 longitudinal:=by unfold longitudinal;fun_prop
  have c:ContDiff ℝ 2 clock:=by unfold clock;fun_prop (disch:=intro x;exact (denom x).ne')
  have s:ContDiff ℝ 2 slope:=by unfold slope;fun_prop
  unfold transverse
  exact (((l.pow 2).add (c.pow 2)).add (s.pow 2)).div (contDiff_const.mul l) (fun x=>mul_ne_zero (by norm_num) (lp x).ne')
theorem primitive_jet (x:ℝ):HasDerivAt primitive (slope x) x:=by
  have d:=((Real.hasDerivAt_sin (2*x)).comp x ((hasDerivAt_id' x).const_mul 2)).div_const 4
  have c:=((((Real.hasDerivAt_sin x).const_mul 2).add ((hasDerivAt_id' x).div_const 2)).add d).div_const 16
  apply HasDerivAt.congr_deriv c
  simp only [slope,Real.cos_two_mul];ring
theorem nonzero_period:(∫x in 0..(2*Real.pi),slope x)=Real.pi/16:=by
  have co:Continuous slope:=by unfold slope;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>primitive_jet x) (co.intervalIntegrable ..)]
  have z:Real.sin (2*(2*Real.pi))=0:=by rw [Real.sin_two_mul,Real.sin_two_pi];ring
  simp [primitive,z] <;>ring
theorem periodic_profiles (x:ℝ):longitudinal (x+2*Real.pi)=longitudinal x ∧transverse (x+2*Real.pi)=transverse x ∧
    clock (x+2*Real.pi)=clock x ∧slope (x+2*Real.pi)=slope x:=by
  simp [longitudinal,transverse,clock,slope]
#print axioms time
#print axioms nonzero_period
end
end LQG.Canonical.ClockPeriod
