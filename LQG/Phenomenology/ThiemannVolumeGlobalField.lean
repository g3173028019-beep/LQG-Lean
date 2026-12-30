import LQG.Phenomenology.ThiemannVolumeFourierReconstruction
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A directly specified angular realization of the prepared spectral state
Global evenness is imposed through |cot b|/γ, computed from Re e^(2ib).
A harmless totalized value at sin b=0 does not change any Haar integral.
We establish a uniform bound, not just compactness of the frequency band. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.FlatFLRW MeasureTheory Real Complex Filter Set
open scoped Topology ComplexConjugate
noncomputable section
local instance :Fact (0<Real.pi):=⟨Real.pi_pos⟩
attribute [local fun_prop] barrier_cont atten_cont

def cchar(z:BCircle):ℝ:=(AddCircle.fourier 1 z).re
def cotRadius(M:Model)(z:BCircle):ℝ:=Real.sqrt ((1+cchar z)/(1-cchar z))/M.γ
def glued (b s y:ℝ):ℂ:=if y≤1 then bandProfile b false s (wall-Real.arcsin y)
    else bandProfile b true s (Real.arcosh (max 1 y))
def globalField(M:Model)(b s:ℝ)(z:BCircle):ℂ:=glued b s (cotRadius M z)
def major(k:ℝ):ℝ:=(1+|barrier k|)/atten k
def fieldBound:ℝ:=∫k in band,major k

theorem integrated_cont (b:ℝ)(out:Bool)(s:ℝ):Continuous (bandProfile b out s):=by
  have c:Continuous (Function.uncurry (bandMode b out s)):=by
    cases out <;> simp only [Function.uncurry_def,bandMode,trClock,wallTrace,outer,inner,Bool.false_eq_true,ite_false,ite_true]
    all_goals fun_prop (disch:=first | exact fun _=>(att_pos _).ne' | exact fun _=>(Real.cosh_pos _).ne')
  have E:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=(volume:Measure ℝ)) c 1 2
  change Continuous (fun x:ℝ=>∫k in Ioc (1:ℝ) 2,bandMode b out s x k)
  simpa only [intervalIntegral.integral_of_le (show (1:ℝ)≤2 by norm_num)] using E

theorem equal_traces (b s:ℝ):bandProfile b false s 0=bandProfile b true s 0:=by
  apply integral_congr_ae;apply Eventually.of_forall;intro k
  simp only [bandMode,wallTrace,Bool.false_eq_true,ite_false,ite_true,sub_zero,add_zero,(matching (Real.cos b) (Real.sin b) k).1]

theorem gluing_cont (b s:ℝ):Continuous (glued b s):=by
  have a:Continuous (fun y:ℝ=>Real.arcosh (max 1 y)):=Real.continuousOn_arcosh.comp_continuous (continuous_const.max continuous_id) (fun y=>show (1:ℝ)≤max 1 y from le_max_left 1 y)
  apply Continuous.if_le ((integrated_cont b false s).comp (continuous_const.sub Real.continuous_arcsin))
    ((integrated_cont b true s).comp a) continuous_id continuous_const
  intro y h;change y=1 at h;subst y;simpa [wall] using equal_traces b s

theorem cchar_cont:Continuous cchar:=Complex.continuous_re.comp (AddCircle.fourier 1).continuous
theorem cchar_even(z:BCircle):cchar (-z)=cchar z:=by
  unfold cchar
  rw [show AddCircle.fourier 1 (-z)=AddCircle.fourier (-1) z by simp [AddCircle.fourier_apply,neg_smul,smul_neg],AddCircle.fourier_neg,Complex.conj_re]

theorem global_even(M:Model)(b s:ℝ)(z:BCircle):globalField M b s (-z)=globalField M b s z:=by simp [globalField,cotRadius,cchar_even]
theorem global_meas (M:Model)(b s:ℝ):Measurable (globalField M b s):=by
  have rc:Measurable (cotRadius M):=by unfold cotRadius;have C:=cchar_cont.measurable;fun_prop
  exact (gluing_cont b s).measurable.comp rc

theorem trClock_unit(s k:ℝ):‖trClock s k‖=1:=by simp [trClock,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
theorem major_int:IntegrableOn major band:=by
  have c:Continuous major:=(continuous_const.add barrier_cont.abs).div atten_cont (fun k=>(att_pos k).ne')
  exact c.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem central_amplitude_le_one(b k y:ℝ):
    |inner (Real.cos b) k (Real.arcsin y)|≤1:=by
  have a:|Real.arcsin y|≤wall:=abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _,Real.arcsin_le_pi_div_two _⟩
  have e:Real.cosh (k*Real.arcsin y)≤Real.cosh (k*wall):=by
    rw [Real.cosh_le_cosh,abs_mul,abs_mul,abs_of_nonneg (show 0≤wall by unfold wall;positivity)]
    exact mul_le_mul_of_nonneg_left a (abs_nonneg _)
  rw [inner,abs_mul,abs_div,abs_of_pos (Real.cosh_pos _),abs_of_pos (Real.cosh_pos _),div_mul_eq_mul_div,div_le_one (Real.cosh_pos _)]
  exact (mul_le_of_le_one_left (Real.cosh_pos _).le (Real.abs_cos_le_one b)).trans e

theorem outer_amplitude_le(b k x:ℝ):|outer (Real.cos b) (Real.sin b) k x|≤1+|barrier k|:=by
  unfold outer
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul]
  have A:=mul_le_mul (Real.abs_cos_le_one b) (Real.abs_cos_le_one (k*(x-wall))) (abs_nonneg _) zero_le_one
  have B:=mul_le_of_le_one_left (abs_nonneg (barrier k)) (Real.abs_sin_le_one b)
  have D:=mul_le_of_le_one_right (mul_nonneg (abs_nonneg (Real.sin b)) (abs_nonneg (barrier k))) (Real.abs_sin_le_one (k*(x-wall)))
  linarith

theorem glued_bound(b s y:ℝ):‖glued b s y‖≤fieldBound:=by
  have aux(out:Bool)(t:ℝ)(h:∀k,|wallTrace b out t k|≤1+|barrier k|):‖bandProfile b out s t‖≤fieldBound:=by
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_of_nonneg (Eventually.of_forall (fun _=>norm_nonneg _)) major_int;apply Eventually.of_forall;intro k
    change ‖bandMode b out s t k‖≤major k
    rw [bandMode,norm_mul,trClock_unit,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (att_pos _)]
    exact div_le_div_of_nonneg_right (h k) (att_pos k).le
  unfold glued;split_ifs
  · apply aux;intro k;simp only [wallTrace,Bool.false_eq_true,ite_false,sub_sub_cancel]
    exact (central_amplitude_le_one b k y).trans (by linarith [abs_nonneg (barrier k)])
  · apply aux;intro k;exact outer_amplitude_le .. 

theorem global_L2(M:Model)(b s:ℝ):MemLp (globalField M b s) 2 bMeasure:=
  MemLp.of_bound (global_meas M b s).aestronglyMeasurable fieldBound (Eventually.of_forall fun z=>glued_bound ..)

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.gluing_cont
#print axioms LQG.Phenomenology.ThiemannQuantum.global_L2
