import LQG.Phenomenology.ThiemannQuantumPackets
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # A genuine compact-band physical state with prescribed interface slope
Prepare a single dk-normalizable spectral profile supported in (1,2].
The coefficient cancels the mode's normalization, the exterior amplitude
normalizer and k tanh(πk/2). At both interfaces the surviving scalar-clock
envelope is a simple finite-band transform; no momentum delta is used. -/
namespace LQG.Phenomenology.ThiemannQuantum
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate
noncomputable section

def band:Set ℝ:=Ioc 1 2
def safeK(k:ℝ):ℝ:=max 1 k
def atten(k:ℝ):ℝ:=safeK k*barrier (safeK k)
def modeScale(k:ℝ):ℝ:=leadingNorm k*Real.sqrt (barrier k)
def prepCoeff (b k:ℝ):ℝ:=‖modeAmp (Real.cos b) (Real.sin b) (safeK k)‖/(modeScale (safeK k)*atten k)
def prepSpectrum(b:ℝ):ℝ→ℂ:=band.indicator (fun k=>(prepCoeff b k:ℂ))
def trClock(s k:ℝ):ℂ:=Complex.exp (((s*k:ℝ):ℂ)*Complex.I)
def wallTrace (b:ℝ)(out:Bool)(t k:ℝ):ℝ:=if out then outer (Real.cos b) (Real.sin b) k (wall+t) else inner (Real.cos b) k (wall-t)
def normalizedTrace (b:ℝ)(out:Bool)(t k:ℝ):ℝ:=modeScale k*wallTrace b out t k/‖modeAmp (Real.cos b) (Real.sin b) k‖
def bandMode(b:ℝ)(out:Bool)(s t k:ℝ):ℂ:=trClock s k*((wallTrace b out t k/atten k:ℝ):ℂ)
def bandProfile(b:ℝ)(out:Bool)(s t:ℝ):ℂ:=∫k in band,bandMode b out s t k
def pulse(s:ℝ):ℂ:=∫k in band,trClock s k

theorem k_on_band {k:ℝ}(h:k∈band):safeK k=k:=max_eq_right h.1.le
theorem k_pos(k:ℝ):0<safeK k:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
theorem bar_pos {k:ℝ}(hk:0<k):0<barrier k:=by
  rw [barrier,Real.tanh_eq_sinh_div_cosh];exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hk (by unfold wall;positivity))) (Real.cosh_pos _)
theorem att_pos (k:ℝ):0<atten k:=mul_pos (k_pos _) (bar_pos (k_pos _))
theorem scale_pos {k:ℝ}(hk:0<k):0<modeScale k:=by unfold modeScale leadingNorm;positivity [bar_pos hk]
theorem scale_eq_appendix {k:ℝ}(hk:0<k):modeScale k=appendixNorm k:=by rw [exact_normalization hk,modeScale,barrier,wall,show k*(Real.pi/2)=Real.pi*k/2 by ring]

theorem barrier_cont:Continuous barrier:=by
  rw [show barrier=(fun k=>(1-qMode k)/(1+qMode k)) from funext barrier_eq]
  have D:Continuous qMode:=by unfold qMode;fun_prop
  exact (continuous_const.sub D).div (continuous_const.add D) (fun k=>by unfold qMode;positivity)
theorem atten_cont:Continuous atten:=(continuous_const.max continuous_id).mul (barrier_cont.comp (continuous_const.max continuous_id))

theorem prepared_cont (b:ℝ):Continuous (prepCoeff b):=by
  have c:Continuous safeK:=continuous_const.max continuous_id
  have bc:=barrier_cont
  have a:Continuous atten:=c.mul (bc.comp c)
  have mc:Continuous (fun k=>modeScale (safeK k)):=by
    unfold modeScale leadingNorm
    exact (continuous_const.div (Real.continuous_sqrt.comp c) (fun k=>(Real.sqrt_pos.mpr (k_pos _)).ne')).mul (Real.continuous_sqrt.comp (bc.comp c))
  have ac:Continuous (fun k=>modeAmp (Real.cos b) (Real.sin b) (safeK k)):=by
    have e(k:ℝ):modeAmp (Real.cos b) (Real.sin b) (safeK k)=(Real.cos b:ℂ)+((Real.sin b*barrier (safeK k):ℝ):ℂ)*Complex.I:=by
      apply Complex.ext <;> simp only [modeAmp,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
    simp_rw [e];fun_prop
  exact ac.norm.div (mc.mul a) (fun k=>mul_ne_zero (scale_pos (k_pos k)).ne' (att_pos k).ne')

theorem prep_mem (b:ℝ):MemLp (prepSpectrum b) 2 momMeasure:=by
  let f:=fun k=>(prepCoeff b k:ℂ)
  have c:Continuous f:=Complex.continuous_ofReal.comp (prepared_cont b)
  have B:MemLp f 2 ((volume:Measure ℝ).restrict band):=by
    apply (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr
    exact (c.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have W:MemLp (band.indicator f) 2 (volume:Measure ℝ):=(memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr B
  exact W.mono_measure Measure.restrict_le_self

theorem mode_reconstructed (b:ℝ)(out:Bool)(s t k:ℝ)(h:k∈band):
    trClock s k*prepSpectrum b k*(normalizedTrace b out t k:ℂ)=bandMode b out s t k:=by
  have hk:0<k:=lt_trans zero_lt_one h.1
  rw [prepSpectrum,indicator_of_mem h,prepCoeff,k_on_band h,normalizedTrace,bandMode]
  push_cast
  have N:‖modeAmp (Real.cos b) (Real.sin b) k‖≠0:=norm_ne_zero_iff.mpr (amp_ne_zero hk b)
  field_simp [Complex.ofReal_ne_zero.mpr N,Complex.ofReal_ne_zero.mpr (scale_pos hk).ne',Complex.ofReal_ne_zero.mpr (att_pos k).ne']

def traceSlope (b:ℝ)(out:Bool)(t k:ℝ):ℝ:=if out then outerSlope (Real.cos b) (Real.sin b) k (wall+t) else -innerSlope (Real.cos b) k (wall-t)

theorem trace_deriv(b:ℝ)(out:Bool)(t k:ℝ):HasDerivAt (fun d=>wallTrace b out d k) (traceSlope b out t k) t:=by
  cases out
  · simpa [wallTrace,traceSlope,Function.comp_def] using ((dinner (Real.cos b) k (wall-t)).comp t ((hasDerivAt_id t).const_sub wall))
  · simpa [wallTrace,traceSlope,Function.comp_def] using ((douter (Real.cos b) (Real.sin b) k (wall+t)).comp t ((hasDerivAt_id t).const_add wall))

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.prep_mem
#print axioms LQG.Phenomenology.ThiemannQuantum.mode_reconstructed
