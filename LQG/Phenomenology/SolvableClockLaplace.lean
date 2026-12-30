import LQG.Phenomenology.SolvableClockFirstSite
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Analytic evaluation of each scalar-clock propagation frequency channel
Integrate k^p exp(−a k) on the physical positive spectral half-line,
including the actual complex clock phase. Integrability, the end at
infinity, and the k=0 boundary are all retained. -/
namespace LQG.Phenomenology.ClockReturn
open Real Complex Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def laplace (p:ℕ)(a:ℂ)(k:ℝ):ℂ:=(k:ℂ)^p*Complex.exp (-a*(k:ℂ))

theorem laplace_norm (p:ℕ)(a:ℂ){k:ℝ}(hk:0≤k):‖laplace p a k‖=k^p*Real.exp (-a.re*k):=by
  simp [laplace,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hk,Complex.norm_exp,Complex.mul_re]

theorem laplace_integrable (p:ℕ){a:ℂ}(ha:0<a.re):IntegrableOn (laplace p a) (Ioi 0):=by
  apply (integrable_norm_iff (μ:=volume.restrict (Ioi (0:ℝ))) (f:=laplace p a) (by unfold laplace;fun_prop)).mp
  have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=(1:ℝ)) (s:=(p:ℝ)) (b:=a.re) (by linarith [Nat.cast_nonneg (α:=ℝ) p]) one_pos ha
  apply h.congr_fun _ measurableSet_Ioi
  intro k hk;dsimp only;rw [laplace_norm p a hk.le,Real.rpow_natCast,Real.rpow_one]

theorem laplace_vanishes (p:ℕ){a:ℂ}(ha:0<a.re):Tendsto (laplace p a) atTop (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p:ℝ) a.re ha).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with k hk
  rw [Real.rpow_natCast,laplace_norm p a hk]

theorem laplace_deriv (p:ℕ)(a:ℂ)(k:ℝ):HasDerivAt (laplace (p+1) a)
    (((p+1:ℕ):ℂ)*laplace p a k-a*laplace (p+1) a k) k:=by
  have h:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 k:=(hasDerivAt_id (k:ℂ)).comp_ofReal
  convert! (h.pow (p+1)).mul ((h.const_mul (-a)).cexp) using 1
  unfold laplace;simp only [Pi.pow_apply,Nat.add_sub_cancel,mul_one,Nat.cast_add,Nat.cast_one];ring

theorem laplace_moment (p:ℕ){a:ℂ}(ha:0<a.re):(∫k in Ioi (0:ℝ),laplace p a k)=(p.factorial:ℂ)/a^(p+1):=by
  have h0:a≠0:=fun h=>by simp [h] at ha
  induction p with
  | zero=>simpa [laplace,h0] using integral_exp_mul_complex_Ioi (a:=-a) (by simpa using ha) 0
  | succ p ih=>
    have hI:= integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ)) (f:=laplace (p+1) a)
        (f':=fun k=>((p+1:ℕ):ℂ)*laplace p a k-a*laplace (p+1) a k)
        (fun k _=>laplace_deriv p a k) (((laplace_integrable p ha).const_mul _).sub ((laplace_integrable (p+1) ha).const_mul _)) (laplace_vanishes (p+1) ha)
    rw [integral_sub ((laplace_integrable p ha).const_mul _) ((laplace_integrable (p+1) ha).const_mul _),integral_const_mul,integral_const_mul,ih] at hI
    rw [show laplace (p+1) a 0=0 by simp [laplace],sub_zero] at hI
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ a (p+1)]
    field_simp [h0] at hI ⊢;linear_combination -hI

end
end LQG.Phenomenology.ClockReturn
#print axioms LQG.Phenomenology.ClockReturn.laplace_moment
