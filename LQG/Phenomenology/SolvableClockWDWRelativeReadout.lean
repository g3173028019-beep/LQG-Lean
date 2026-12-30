import LQG.Phenomenology.SolvableClockWDWSubleadingPhase

/-! # Physical amplitude and quadrature after referencing the continuum
The N⁻² relative amplitude shift is positive at every k>0, whereas the
quadrature shift changes sign at k=√2 for the fixed log(4N) convention. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front Complex Real Filter
open scoped Topology
noncomputable section

def relativeTransfer(n:ℕ)(k:ℝ):ℂ:=demodulate n k/gphase k

theorem dispersive_ratio(k:ℝ):
    dispersive k/gphase k=(3*(k:ℂ)^2+I*(k:ℂ)*(2-(k:ℂ)^2))/48:=by
  let z:=1-I*(k:ℂ)
  have r:z.re=1:=by unfold z;simp [Complex.mul_re]
  have nz:z≠0:=by intro e;simp [e] at r
  have n1:z+1≠0:=by intro e;have h:=congrArg Complex.re e;simp [r] at h
  have ng:Gamma z≠0:=Gamma_ne_zero_of_re_pos (by rw [r];norm_num)
  change I*k*Gamma (3-I*k)/48/Gamma z=_
  rw [show 3-I*(k:ℂ)=(z+1)+1 by unfold z;ring,Gamma_add_one _ n1,Gamma_add_one _ nz]
  field_simp [ng];dsimp [z];ring_nf;simp [I_sq];ring

theorem relative_convergence(k:ℝ):
    Tendsto (fun n=>(count n:ℂ)^2*(relativeTransfer n k-1)) atTop
      (𝓝 ((3*(k:ℂ)^2+I*(k:ℂ)*(2-(k:ℂ)^2))/48)):=by
  have h:=(dispersive_limit k).div_const (gphase k)
  rw [dispersive_ratio] at h
  have nz:gphase k≠0:=Gamma_ne_zero_of_re_pos (by simp [Complex.mul_re])
  apply h.congr;intro n;dsimp [relativeTransfer];field_simp [nz]

theorem physical_quadratures (k:ℝ):
    Tendsto (fun n=>(count n)^2*((relativeTransfer n k).re-1)) atTop (𝓝 (k^2/16)) ∧
    Tendsto (fun n=>(count n)^2*(relativeTransfer n k).im) atTop (𝓝 (k*(2-k^2)/48)):=by
  have h:=relative_convergence k
  constructor
  · have t:=Complex.continuous_re.continuousAt.tendsto.comp h
    convert t using 1 <;> simp [Function.comp_def,Complex.mul_re,Complex.mul_im,pow_two,div_eq_mul_inv] <;> ring
  · have t:=Complex.continuous_im.continuousAt.tendsto.comp h
    convert t using 1 <;> simp [Function.comp_def,Complex.mul_re,Complex.mul_im,pow_two,div_eq_mul_inv]

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.physical_quadratures
