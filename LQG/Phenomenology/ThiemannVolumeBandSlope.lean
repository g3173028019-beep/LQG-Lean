import LQG.Phenomenology.ThiemannVolumePreparedBand
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Time-resolved slopes of the prepared physical state
They are −cos β times the unit-width clock pulse on the inner chart and
−sin β times the *same* pulse outside. Its zeros are the nonzero integer
periods: no use of Dirac delta modes or a nonexistent kinetic norm in x. -/
namespace LQG.Phenomenology.ThiemannQuantum
open MeasureTheory Real Complex Filter Set
open scoped Topology
noncomputable section
attribute [local fun_prop] barrier_cont atten_cont

def bandSlope(b:ℝ)(out:Bool)(s t k:ℝ):ℂ:=trClock s k*((traceSlope b out t k/atten k:ℝ):ℂ)
def faceCoef(b:ℝ)(out:Bool):ℝ:=if out then -Real.sin b else -Real.cos b

theorem pulse_derivative (s k:ℝ):HasDerivAt (trClock s) ((s:ℂ)*I*trClock s k) k:=by
  have e:=(((((hasDerivAt_id k).const_mul s).ofReal_comp).mul_const I).cexp)
  apply e.congr_deriv;unfold trClock;dsimp;push_cast;ring

theorem bandMode_derivative (b:ℝ)(out:Bool)(s t k:ℝ):
    HasDerivAt (fun z=>bandMode b out s z k) (bandSlope b out s t k) t:=
  (((trace_deriv b out t k).div_const (atten k)).ofReal_comp).const_mul (trClock s k)

theorem derivative_cont (b:ℝ)(out:Bool)(s:ℝ):
    Continuous (fun p:ℝ×ℝ=>bandSlope b out s p.1 p.2):=by
  cases out <;> simp only [bandSlope,trClock,traceSlope,outerSlope,innerSlope,Bool.false_eq_true,ite_false,ite_true]
  all_goals fun_prop (disch:=first | exact fun _=>(att_pos _).ne' | exact fun _=>(Real.cosh_pos _).ne')

theorem amplitude_cont(b:ℝ)(out:Bool)(s t:ℝ):Continuous (bandMode b out s t):=by
  change Continuous (fun k=>bandMode b out s t k)
  cases out <;> simp only [bandMode,trClock,wallTrace,outer,inner,Bool.false_eq_true,ite_false,ite_true]
  all_goals fun_prop (disch:=first | exact fun _=>(att_pos _).ne' | exact fun _=>(Real.cosh_pos _).ne')

theorem at_wall (b:ℝ)(out:Bool)(s:ℝ){k:ℝ}(h:k∈band):
    bandSlope b out s 0 k=(faceCoef b out:ℂ)*trClock s k:=by
  have hk:0<k:=lt_trans zero_lt_one h.1
  have d:atten k=k*barrier k:=by rw [atten,k_on_band h]
  have r:traceSlope b out 0 k/atten k=faceCoef b out:=by
    cases out
    · rw [d];simp only [traceSlope,Bool.false_eq_true,if_false,sub_zero,innerSlope,faceCoef]
      rw [barrier,Real.tanh_eq_sinh_div_cosh];field_simp [hk.ne',(Real.cosh_pos _).ne',(Real.sinh_pos_iff.mpr (mul_pos hk (show 0<wall by unfold wall;positivity))).ne']
    · rw [d];simp [traceSlope,faceCoef,outerSlope];field_simp [hk.ne',(bar_pos hk).ne']
  rw [bandSlope,r,mul_comm]

theorem physical_band_slope (b:ℝ)(out:Bool)(s:ℝ):
    HasDerivAt (bandProfile b out s) ((faceCoef b out:ℂ)*pulse s) 0:=by
  let D:=bandSlope b out s;let F:=bandMode b out s
  have cont:=derivative_cont b out s
  let box: Set (ℝ×ℝ):=Icc (-1) 1 ×ˢ Icc 1 2
  have cb:IsCompact box:=isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩:=cb.bddAbove_image cont.norm.continuousOn
  haveI:IsFiniteMeasure ((volume:Measure ℝ).restrict band):=⟨by simp [band,Real.volume_Ioc]⟩
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) (x₀:=0) (s:=Ioo (-1) 1)
    (μ:=volume.restrict band) (bound:=fun _=>C) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall (fun t=>(amplitude_cont b out s t).aestronglyMeasurable))
    ((amplitude_cont b out s 0).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (by filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet band from measurableSet_Ioc)] with k hk
        intro t ht; exact hC ⟨(t,k),⟨⟨ht.1.le,ht.2.le⟩,⟨hk.1.le,hk.2⟩⟩,rfl⟩)
    (integrable_const C) (Eventually.of_forall (fun k t _=>bandMode_derivative b out s t k))
  apply H.2.congr_deriv
  rw [pulse,←integral_const_mul]
  exact setIntegral_congr_fun (show MeasurableSet band from measurableSet_Ioc) (fun k h=>at_wall b out s h)

theorem pulse_zero_clock:pulse 0=1:=by norm_num [pulse,band,trClock,Measure.real,Real.volume_Ioc]

theorem pulse_nonzero {s:ℝ}(h:trClock s 1≠1):pulse s≠0:=by
  have d:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(1:ℝ)) (b:=2) (f:=trClock s)
    (fun k _=>pulse_derivative s k) (by exact ((continuous_const.mul (show Continuous (trClock s) by unfold trClock;fun_prop))).intervalIntegrable ..)
  rw [intervalIntegral.integral_of_le (by norm_num),integral_const_mul] at d
  change (s:ℂ)*I*pulse s=trClock s 2-trClock s 1 at d
  have a:trClock s 2=trClock s 1*trClock s 1:=by unfold trClock;rw [←Complex.exp_add];congr 1;push_cast;ring
  have n:trClock s 1≠0:=Complex.exp_ne_zero _
  intro z;rw [z,mul_zero,a] at d
  exact h ((mul_eq_zero.mp (show trClock s 1*(trClock s 1-1)=0 by linear_combination -d)).resolve_left n |> sub_eq_zero.mp)

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.physical_band_slope
#print axioms LQG.Phenomenology.ThiemannQuantum.pulse_nonzero
