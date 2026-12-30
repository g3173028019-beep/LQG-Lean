import LQG.Phenomenology.SolvableClockSinePropagation
import LQG.Phenomenology.SolvableClockEvanescentVolume

/-! # The scalar-clock wave kernel with actual finite-volume polynomial filters
Spatial polynomials act on the physical Jacobi lattice, not on the bounded
density. Every finite wave row is integrable using the original folded
spectral weight, including the Klein–Gordon k⁻¹ factor at zero. -/
namespace LQG.Phenomenology.ClockReturn.Quadrature
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.SpectralDomain
open Real Complex Filter Set MeasureTheory Polynomial
open scoped Topology
noncomputable section

def modal (p:ℝ[X])(k:ℝ):ℂ:=(p.eval (k^2):ℝ)
def lineW (p:ℝ[X])(s k:ℝ):ℂ:=modal p k*kgChannel s k
def lineU (p:ℝ[X])(s k:ℝ):ℂ:=modal p k*((firstWeight k:ℂ)*branch s k)
def waveKernel (p:ℝ[X])(s:ℝ):ℂ:=∫k in Ioi (0:ℝ),lineW p s k
def schKernel (p:ℝ[X])(s:ℝ):ℂ:=∫k in Ioi (0:ℝ),lineU p s k

theorem band_int (p:ℝ[X])(a:ℕ)(s:ℝ):IntegrableOn (fun k=>modal p k*inserted a s k) (Ioi 0):=by
  apply (channel_integrable a (p.map Complex.ofRealHom) s).congr
  apply Eventually.of_forall;intro k;unfold channel modal
  rw [←Complex.ofReal_pow,show ((k^2:ℝ):ℂ)=Complex.ofRealHom (k^2) by rfl,eval_map_apply];rfl

theorem unitary_int (p:ℝ[X])(s:ℝ):IntegrableOn (lineU p s) (Ioi 0):=by
  apply (band_int p 0 s).congr;apply Eventually.of_forall;intro k
  simp only [lineU,branch,inserted,pow_zero,one_mul]

theorem wave_int (p:ℝ[X])(s:ℝ):IntegrableOn (lineW p s) (Ioi 0):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    apply (hp.add hq).congr;apply Eventually.of_forall;intro k
    simp only [lineW,modal,eval_add,ofReal_add,Pi.add_apply,add_mul]
  | monomial n a=>
    cases n with
    | zero=>
      apply ((kg_channel_int s).const_mul (a:ℂ)).congr;apply Eventually.of_forall;intro k
      simp only [lineW,modal,eval_monomial,pow_zero,mul_one]
    | succ n=>
      apply ((inserted_integrable (2*n+1) s).const_mul (a:ℂ)).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      unfold lineW modal kgChannel kgWeight branch inserted;rw [eval_monomial];push_cast
      have h:(k:ℂ)≠0:=by exact_mod_cast (show 0<k from hk).ne'
      rw [pow_succ ((k:ℂ)^2),←pow_mul];field_simp [h];ring

theorem differentiated_weight (p:ℝ[X])(a:ℕ):IntegrableOn
    (fun k=>‖modal p k*(k:ℂ)^a*(firstWeight k:ℂ)‖) (Ioi (0:ℝ)):=by
  apply (band_int p a 0).norm.congr;apply Eventually.of_forall;intro k;unfold inserted
  simp only [ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,mul_assoc]

theorem connect_wave (p:ℝ[X])(s:ℝ):schKernel p s=observed 0 (p.map Complex.ofRealHom) s:=by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro k _;unfold channel lineU modal branch inserted;rw [←Complex.ofReal_pow,show ((k^2:ℝ):ℂ)=Complex.ofRealHom (k^2) by rfl,eval_map_apply]
  simp only [pow_zero,one_mul];rfl

theorem wave_add (p q:ℝ[X])(s:ℝ):waveKernel (p+q) s=waveKernel p s+waveKernel q s:=by
  unfold waveKernel;rw [←integral_add (wave_int p s) (wave_int q s)];apply integral_congr_ae;apply Eventually.of_forall;intro k
  simp only [lineW,modal,eval_add,ofReal_add,add_mul]

theorem wave_scale (a:ℝ)(p:ℝ[X])(s:ℝ):waveKernel (C a*p) s=(a:ℂ)*waveKernel p s:=by
  unfold waveKernel;rw [←integral_const_mul];apply integral_congr_ae;apply Eventually.of_forall;intro k
  simp only [lineW,modal,eval_mul,eval_C,ofReal_mul,mul_assoc]

end
end LQG.Phenomenology.ClockReturn.Quadrature
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.wave_int
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.connect_wave
