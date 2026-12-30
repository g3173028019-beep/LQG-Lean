import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! # Radian-frequency half-line inversion with its actual normalization
The scalar clock uses sin(sk), while mathlib's ordinary Fourier kernel
contains 2π. For integrable odd signals the exact sine inversion coefficient
is 2/π. Only continuity at the measured nonzero momentum is required. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open Real Complex FourierTransform MeasureTheory Filter Set
open scoped FourierTransform Topology
noncomputable section

def sineIntegral(f:ℝ→ℝ)(k:ℝ):ℝ:=∫s in Ioi (0:ℝ),f s*Real.sin (k*s)

private theorem fold (g:ℝ→ℂ)(h:Integrable g):
    (∫t,g t)=∫t in Ioi (0:ℝ),g (-t)+g t:=by
  have hn:Integrable (fun t=>g (-t)):=by simpa using h.comp_mul_left' (show (-1:ℝ)≠0 by norm_num)
  rw [integral_add hn.integrableOn h.integrableOn,integral_comp_neg_Ioi,neg_zero,intervalIntegral.integral_Iic_add_Ioi h.integrableOn h.integrableOn]

theorem odd_fourier (f:ℝ→ℝ)(hf:Integrable f)(ho:∀t,f (-t)= -f t)(x:ℝ):
    𝓕 (fun t:ℝ=>(f t:ℂ)) x=(-2*I)*(sineIntegral f (2*π*x):ℂ):=by
  let G(t:ℝ):ℂ:=Complex.exp ((-2*π*t*x:ℝ)*I)*(f t:ℂ)
  have hg:Integrable G:=by
    apply hf.norm.mono' ((show Continuous (fun t:ℝ=>Complex.exp ((-2*π*t*x:ℝ)*I)) by fun_prop).aestronglyMeasurable.mul hf.ofReal.aestronglyMeasurable)
    apply Eventually.of_forall;intro t;change ‖Complex.exp ((-2*π*t*x:ℝ)*I)*(f t:ℂ)‖≤‖f t‖;rw [norm_mul,Complex.norm_exp_mul_I,Complex.ofReal_im,neg_zero,Real.exp_zero,one_mul,Complex.norm_real]
  rw [Real.fourier_real_eq_integral_exp_smul];change (∫t,G t)=_
  rw [fold G hg,sineIntegral,←integral_complex_ofReal,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro t _
  let a:=2*π*x*t
  dsimp only;unfold G;rw [ho t,show -2*π*(-t)*x=a by unfold a;ring,show -2*π*t*x= -a by unfold a;ring]
  change Complex.exp ((a:ℂ)*I)*(-f t:ℝ)+Complex.exp (((-a:ℝ):ℂ)*I)*(f t:ℂ)=(-2*I)*((f t*Real.sin a:ℝ):ℂ)
  simp only [Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,←Complex.ofReal_sin,Complex.ofReal_mul];ring

theorem sine_inversion {f g:ℝ→ℝ}(hf:Integrable f)(hg:Integrable g)(fo:∀t,f (-t)= -f t)(go:∀t,g (-t)= -g t)
    (fg:∀s,sineIntegral f s=g s){k:ℝ}(hc:ContinuousAt f k):
    f k=(2/π)*sineIntegral g k:=by
  let F:=fun t:ℝ=>(f t:ℂ)
  let G:=fun t:ℝ=>g ((2*π)*t)
  have hG:Integrable G:=hg.comp_mul_left' (by positivity:(2*π:ℝ)≠0)
  have hGo(t:ℝ):G (-t)= -G t:=by unfold G;rw [mul_neg,go]
  have eq:𝓕 F=(-2*I) • (fun t:ℝ=>(G t:ℂ)):=by
    funext t;exact (odd_fourier f hf fo t).trans (by rw [fg];rfl)
  have hF:Integrable (𝓕 F):=by rw [eq];exact hG.ofReal.const_mul _
  have H:=hf.ofReal.fourierInv_fourier_eq hF (Complex.continuous_ofReal.continuousAt.comp hc)
  have scalar (r:ℂ)(f:ℝ→ℂ)(t:ℝ):𝓕 (r • f) t=r*𝓕 f t:=by
    rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,←integral_const_mul]
    apply integral_congr_ae;apply Eventually.of_forall;intro s;simp only [Pi.smul_apply,smul_eq_mul];ring
  rw [Real.fourierInv_eq_fourier_neg,eq,scalar,odd_fourier G hG hGo] at H
  have R:sineIntegral G (2*π*(-k))= -(2*π)⁻¹*sineIntegral g k:=by
    unfold sineIntegral
    calc _= -∫s in Ioi (0:ℝ),(fun u=>g u*Real.sin (k*u)) ((2*π)*s):=by
            rw [←integral_neg];apply setIntegral_congr_fun measurableSet_Ioi;intro s _;dsimp only;unfold G
            rw [show 2*π*(-k)*s= -(k*(2*π*s)) by ring,Real.sin_neg,mul_neg]
         _=_:=by simpa only [mul_zero,smul_eq_mul,neg_mul] using congrArg Neg.neg (integral_comp_mul_left_Ioi (fun u:ℝ=>g u*Real.sin (k*u)) 0 (show 0<2*π by positivity))
  rw [R] at H;change _=(f k:ℂ) at H
  have HH:=congrArg Complex.re H
  simp [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im] at HH
  field_simp [pi_ne_zero] at HH ⊢;linarith

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.sine_inversion
