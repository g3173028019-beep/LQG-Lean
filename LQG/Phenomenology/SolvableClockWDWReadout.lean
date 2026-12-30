import LQG.Phenomenology.SolvableClockWDWCharacteristic

/-! # A phase-sensitive measurement of the exact radial transfer
Demodulating the positive-time sine response, including its amplitude
normalization, has complex gain Γ(1−ik) at large volume. The result concerns
the *actual* responseSite derived from the quantum Jacobi generator.
The finite-volume integration here is over all positive times. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.DensityWeyl LQG.Phenomenology.SpectralDomain Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

theorem full_image(n:ℕ):front n '' Ioi (0:ℝ)=Ioi 0:=by
  ext v;constructor
  · rintro ⟨t,h,rfl⟩;exact front_pos _ h
  · intro h;exact ⟨timeQ n v,quantile_pos n h,front_quantile n h⟩

theorem full_front_change (n:ℕ)(g:ℝ→ℂ):
    (∫t in Ioi (0:ℝ),((siteWeight n/2*responseSite n t:ℝ):ℂ)*g t)=
    ∫v in Ioi (0:ℝ),(Real.exp (-v):ℂ)*g (timeQ n v):=by
  conv_rhs=>rw [←full_image n]
  rw [integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi (fun t ht=>(front_deriv n ht).hasDerivWithinAt) (front_decreasing n).antitoneOn]
  apply setIntegral_congr_fun measurableSet_Ioi;intro t ht;dsimp only
  rw [quantile_front n ht,←front_jac n ht,Complex.ofReal_mul,mul_assoc,Complex.real_smul]

theorem absolute_response (n:ℕ):IntegrableOn (responseSite n) (Ioi 0):=by
  have H:=full_front_change n (fun _=>1)
  simp only [mul_one,Complex.ofReal_mul,integral_const_mul,integral_complex_ofReal,integral_exp_neg_Ioi_zero,Complex.ofReal_one] at H
  by_contra z
  rw [integral_undef z,Complex.ofReal_zero,mul_zero] at H;exact zero_ne_one H

def demodulate(n:ℕ)(k:ℝ):ℂ:=
  ∫t in Ioi (0:ℝ),((siteWeight n/2*responseSite n t:ℝ):ℂ)*branch (t-centerTime n) k

theorem actual_demodulate(k:ℝ):Tendsto (fun n=>demodulate n k) atTop (𝓝 (Complex.Gamma (1-Complex.I*(k:ℂ)))):=by
  apply (gumbel_phase k).congr
  intro n;exact (full_front_change n (fun t=>branch (t-centerTime n) k)).symm

theorem phase_unwind (k:ℝ)(n:ℕ):
    (∫t in Ioi (0:ℝ),((siteWeight n/2*responseSite n t:ℝ):ℂ)*branch t k)=
      branch (centerTime n) k*demodulate n k:=by
  unfold demodulate;rw [←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro t _
  dsimp only;rw [←mul_left_comm];congr 1;unfold branch;rw [←Complex.exp_add,Complex.ofReal_sub];congr 1;ring

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.actual_demodulate
