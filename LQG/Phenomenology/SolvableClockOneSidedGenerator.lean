import LQG.Phenomenology.SolvableClockPoissonMultiplier
import LQG.Phenomenology.SolvableClockImpulseReadouts

/-! # The missing odd part of the actual positive-frequency clock
The real, spatially localized impulse is not the single-orientation
propagator. Its imaginary part equals the absolutely convergent half-
Laplacian of the impulse in scalar time. The cancellation at u=0 is
kept inside the integrand; no principal-value manipulation is used. -/
namespace LQG.Phenomenology.ClockReturn.Poisson
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.SpectralDomain
open Real Complex MeasureTheory Filter Set Polynomial
open scoped Topology
noncomputable section

def spectralSin (p:ℝ[X])(s k:ℝ):ℝ:=p.eval (k^2)*firstWeight k*Real.sin (s*k)
def filteredSin (p:ℝ[X])(s k:ℝ):ℝ:=spectralSin p s k/k

theorem actual_im (p:ℝ[X])(s k:ℝ):(lineU p s k).im=spectralSin p s k:=by
  simp [lineU,modal,branch,spectralSin,Complex.mul_re,Complex.mul_im,Complex.exp_im,mul_assoc]

theorem filtered_im (p:ℝ[X])(s k:ℝ):(lineW p s k).im=filteredSin p s k:=by
  simp [lineW,modal,kgChannel,kgWeight,branch,filteredSin,spectralSin,Complex.mul_re,Complex.mul_im,Complex.exp_im];ring

theorem sine_int (p:ℝ[X])(s:ℝ):IntegrableOn (spectralSin p s) (Ioi 0):=by
  apply (unitary_int p s).im.congr;apply Eventually.of_forall;intro k;exact actual_im _ _ _

theorem filtered_int (p:ℝ[X])(s:ℝ):IntegrableOn (filteredSin p s) (Ioi 0):=by
  apply (wave_int p s).im.congr;apply Eventually.of_forall;intro k;exact filtered_im _ _ _

theorem sine_amp (p:ℝ[X])(s:ℝ):(schKernel p s).im=∫k in Ioi (0:ℝ),spectralSin p s k:=by
  change RCLike.im (∫k in Ioi (0:ℝ),lineU p s k)=_;rw [←integral_im (unitary_int p s)]
  exact integral_congr_ae (Eventually.of_forall (actual_im p s))

theorem sine_filtered (p:ℝ[X])(s:ℝ):sineMode p s=∫k in Ioi (0:ℝ),filteredSin p s k:=by
  change RCLike.im (∫k in Ioi (0:ℝ),lineW p s k)=_;rw [←integral_im (wave_int p s)]
  exact integral_congr_ae (Eventually.of_forall (filtered_im p s))

def secondDiff (f:ℝ→ℝ)(s u:ℝ):ℝ:=(2*f s-f (s+u)-f (s-u))/u^2

private theorem row_diff (p:ℝ[X])(s u:ℝ):secondDiff (sineMode p) s u=
    ∫k in Ioi (0:ℝ),2*filteredSin p s k*kernel k u:=by
  have H(k:ℝ):2*filteredSin p s k*kernel k u=(2*filteredSin p s k-filteredSin p (s+u) k-filteredSin p (s-u) k)/u^2:=by
    unfold filteredSin spectralSin kernel
    rw [add_mul,sub_mul,Real.sin_add,Real.sin_sub,mul_comm k u];ring
  have h1:IntegrableOn (fun k=>2*filteredSin p s k-filteredSin p (s+u) k) (Ioi 0):=((filtered_int p s).const_mul 2).sub (filtered_int p (s+u))
  simp_rw [H,integral_div,integral_sub h1 (filtered_int p (s-u)),integral_sub ((filtered_int p s).const_mul 2) (filtered_int p (s+u)),integral_const_mul,secondDiff,sine_filtered]

private theorem joint_int (p:ℝ[X])(s:ℝ):let μ:=volume.restrict (Ioi (0:ℝ));
    Integrable (fun z:ℝ×ℝ=>2*filteredSin p s z.1*kernel z.1 z.2) (μ.prod μ):=by
  dsimp only;apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable;unfold filteredSin spectralSin firstWeight kernel;fun_prop)).mpr;constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk;exact (kernel_int hk).const_mul _
  · apply ((sine_int p s).norm.const_mul π).congr;filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    change 0<k at hk
    change π*‖spectralSin p s k‖=∫u in Ioi (0:ℝ),‖2*filteredSin p s k*kernel k u‖
    have nn (u:ℝ):0≤kernel k u:=div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg _)
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nn _),integral_const_mul,true_multiplier hk,filteredSin,abs_div,abs_of_pos hk,abs_of_pos (by norm_num : (0:ℝ)<2)];field_simp [hk.ne'] <;> ring

theorem absolute_generator (p:ℝ[X])(s:ℝ):(∫u in Ioi (0:ℝ),secondDiff (sineMode p) s u)=π*(schKernel p s).im:=by
  let μ:=volume.restrict (Ioi (0:ℝ));simp_rw [row_diff]
  rw [←integral_integral_swap (joint_int p s)];simp_rw [integral_const_mul];rw [sine_amp,←integral_const_mul]
  apply integral_congr_ae;filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  change 0<k at hk
  rw [true_multiplier hk,filteredSin];field_simp [hk.ne'] <;> ring

end
end LQG.Phenomenology.ClockReturn.Poisson
#print axioms LQG.Phenomenology.ClockReturn.Poisson.absolute_generator
