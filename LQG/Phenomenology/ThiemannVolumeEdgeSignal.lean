import LQG.Phenomenology.ThiemannVolumeOscillatoryBand
import LQG.Phenomenology.ThiemannVolumeGlobalField

/-! # Actual two-edge signal of the prepared Thiemann physical packet
The two incoming/outgoing WDW waves at the GR end have different
coefficients fixed by the extension. The complex edge observable below
is determined by the same matched modes used at the de Sitter wall. -/
namespace LQG.Phenomenology.ThiemannQuantum
open MeasureTheory Complex Filter Set
open scoped Topology
noncomputable section

def edgeA (b s k:ℝ):ℂ:=(Real.cos b:ℂ)*trClock s k/((k:ℂ)*(barrier k:ℂ))
def edgeB (b s k:ℝ):ℂ:=(Real.sin b:ℂ)*trClock s k/(k:ℂ)
def edgeWeight (b s:ℝ)(out:Bool)(k:ℝ):ℂ:=(edgeA b s k+(if out then I else -I)*edgeB b s k)/2
def grSignal(b s t:ℝ):ℂ:=edgeTerm (edgeWeight b s true) t-edgeTerm (edgeWeight b s false) (-t)

theorem weight_smooth (b s:ℝ)(o:Bool):posSmooth (edgeWeight b s o):=by
  have C:ContDiff ℝ 1 barrier:=by
    unfold barrier;simp_rw [Real.tanh_eq_sinh_div_cosh];fun_prop (disch:=intro x;exact (Real.cosh_pos _).ne')
  have R:ContDiff ℝ 1 ((↑):ℝ→ℂ):=Complex.ofRealCLM.contDiff
  have r:ContDiff ℝ 1 (fun k:ℝ=>s*k):=contDiff_const.mul contDiff_id
  have ce:ContDiff ℝ 1 (trClock s):=(((R.comp r).mul contDiff_const).cexp)
  have K:ContDiffOn ℝ 1 (fun k:ℝ=>(k:ℂ)) (Ioi 0):=R.contDiffOn
  have H:ContDiffOn ℝ 1 (fun k:ℝ=>(barrier k:ℂ)) (Ioi 0):=(R.comp C).contDiffOn
  have hp(k:ℝ)(hk:k∈Ioi (0:ℝ)):(k:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (show 0<k from hk).ne'
  have ha(k:ℝ)(hk:k∈Ioi (0:ℝ)):(k:ℂ)*(barrier k:ℂ)≠0:=mul_ne_zero (hp k hk) (Complex.ofReal_ne_zero.mpr (bar_pos hk).ne')
  have U:ContDiffOn ℝ 1 (fun k:ℝ=>(Real.cos b:ℂ)*trClock s k) (Ioi 0):=contDiffOn_const.mul ce.contDiffOn
  have V:ContDiffOn ℝ 1 (fun k:ℝ=>(Real.sin b:ℂ)*trClock s k) (Ioi 0):=contDiffOn_const.mul ce.contDiffOn
  have A:posSmooth (edgeA b s):=by
    apply (U.mul ((K.mul H).inv ha)).congr
    intro x _;simp [edgeA,div_eq_mul_inv]
  have B:posSmooth (edgeB b s):=by
    apply (V.mul (K.inv hp)).congr
    intro x _;simp [edgeB,div_eq_mul_inv]
  exact (A.add (contDiffOn_const.mul B)).div_const _

theorem clock_trig(t k:ℝ):trClock t k=(Real.cos (k*t):ℂ)+(Real.sin (k*t):ℂ)*I:=by
  unfold trClock;rw [mul_comm t k,Complex.exp_mul_I];push_cast;rfl

theorem angular_split(b s t:ℝ){k:ℝ}(hk:k∈band):
    bandMode b true s t k=trClock t k*edgeWeight b s true k+trClock (-t) k*edgeWeight b s false k:=by
  rw [clock_trig t k,clock_trig (-t) k,mul_neg,Real.cos_neg,Real.sin_neg]
  simp only [bandMode,wallTrace,ite_true,outer,add_sub_cancel_left,atten,k_on_band hk,edgeWeight,ite_false,edgeA,edgeB]
  push_cast
  have K:((k:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one hk.1).ne'
  have B:(barrier k:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (bar_pos (lt_trans zero_lt_one hk.1)).ne'
  field_simp [K,B];ring_nf; simp [Complex.I_sq,sub_eq_add_neg]

theorem band_split(b s t:ℝ):
    bandProfile b true s t=bandAmp (edgeWeight b s true) t+bandAmp (edgeWeight b s false) (-t):=by
  unfold bandProfile bandAmp
  rw [←integral_add (rect_int ((weight_smooth b s true).continuousOn.mono band_sub_pos) t) (rect_int ((weight_smooth b s false).continuousOn.mono band_sub_pos) (-t))]
  apply setIntegral_congr_fun measurableSet_Ioc;intro k hk;exact angular_split b s t hk

theorem outer_decay (b s:ℝ):Tendsto (bandProfile b true s) atTop (𝓝 0):=by
  simp_rw [funext (band_split b s)]
  simpa using (rect_decay (edgeWeight b s true)).1.add ((rect_decay (edgeWeight b s false)).2.comp tendsto_neg_atTop_atBot)

theorem gr_asymptotic (b s:ℝ):
    Tendsto (fun t:ℝ=>((t:ℂ)*I)*bandProfile b true s t-grSignal b s t) atTop (𝓝 0):=by
  have E(t:ℝ):((t:ℂ)*I)*bandProfile b true s t-grSignal b s t=
      bandAmp (deriv (edgeWeight b s false)) (-t)-bandAmp (deriv (edgeWeight b s true)) t:=by
    rw [band_split,grSignal]
    have P:=sharp_band_ibp (weight_smooth b s true) t
    have M:=sharp_band_ibp (weight_smooth b s false) (-t)
    push_cast at M;linear_combination P-M
  simp_rw [E];simpa using ((rect_decay (deriv (edgeWeight b s false))).2.comp tendsto_neg_atTop_atBot).sub (rect_decay (deriv (edgeWeight b s true))).1

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.gr_asymptotic
