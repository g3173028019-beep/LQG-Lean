import LQG.Phenomenology.SolvableClockCoherentImpulse
import LQG.Phenomenology.SolvableClockLogDomain

/-! # An observable normalized interference signal, not a suppressed source norm
The actual norm has interference terms at both T and 2T, known explicitly
from Craig's real first-volume return. For a fixed nonzero preparation spacing
and nonzero measurement clock, the logarithmic moment threshold moves from
five (one bare microscopic ket) to nine (one pure three-pulse state). -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Spectral LQG.Phenomenology.ClockReturn.Dilution LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.DensityWeyl LQG.Phenomenology.QuantumDensity
open Real Filter Set MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

def realReturn(s:ℝ):ℝ:=(1-(rapid s)^2)*(1-3*(rapid s)^2)
private theorem return_formula(s:ℝ):(transition 0 0 s).re=realReturn s:=by rw [cosine_all_volumes];simp [realReturn,siteWeight]
private theorem return_even(s:ℝ):realReturn (-s)=realReturn s:=by rw [←return_formula,opposite_clock,Complex.conj_re,return_formula]
private theorem return_origin:realReturn 0=1:=by simp [realReturn,rapid]

def normFactor(T:ℝ):ℝ:=6-8*realReturn T+2*realReturn (2*T)

theorem pulse_norm(T:ℝ):‖clockPulse T‖^2=normFactor T:=by
  let x:ℝ→Hilb:=fun t=>concreteClock.evolve t (eye 0)
  have h0:x 0=eye 0:=clock_identity concrete_group _
  have hg(a b:ℝ):(inner ℂ (x a) (x b)).re=realReturn (b-a):=by rw [show inner ℂ (x a) (x b)=_ from actual_gram concrete_group a b,return_formula]
  have hp:clockPulse T=x T-(x 0+x 0)+x (-T):=by rw [h0,clockPulse,two_smul]
  rw [←inner_self_eq_norm_sq (𝕜:=ℂ),hp];change (inner ℂ _ _).re=_
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,Complex.add_re,Complex.sub_re,hg,sub_self,sub_zero,zero_sub,sub_neg_eq_add,add_zero,neg_sub,return_even,return_origin]
  rw [show T+T=2*T by ring];unfold normFactor;ring_nf;rw [return_even];ring

theorem normFactor_pos {T:ℝ}(ht:T≠0):0<normFactor T:=by
  rw [←pulse_norm];apply sq_pos_of_pos;apply norm_pos_iff.mpr;intro h
  have H:=unnormalized_pulse_born T 1;rw [h] at H;simp only [map_zero,FunLike.coe_zero,Pi.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,one_pow,mul_one] at H
  have H0: (0:ℝ)=9216*T^4/π^2:=tendsto_nhds_unique tendsto_const_nhds H
  have hh:0<9216*T^4/π^2:=by positivity [pow_pos (sq_pos_of_ne_zero ht) 2,pi_pos]
  exact hh.ne' H0.symm

def unitPulse(T:ℝ):Hilb:=((‖clockPulse T‖⁻¹:ℝ):ℂ) • clockPulse T

theorem unit_norm {T:ℝ}(ht:T≠0):‖unitPulse T‖=1:=by
  have hp:‖clockPulse T‖≠0:=fun h=>by have H:=normFactor_pos ht;rw [←pulse_norm,h] at H;norm_num at H
  rw [unitPulse,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hp]

def pulseProb(T s:ℝ)(n:ℕ):ℝ:=‖concreteClock.evolve s (unitPulse T) n‖^2

theorem normalized_pulse_born(T s:ℝ):
    Tendsto (fun n:ℕ=>count n*centerTime n^10*pulseProb T s n) atTop (𝓝 (9216*s^2*T^4/(π^2*normFactor T))):=by
  have H:=(unnormalized_pulse_born T s).div_const (normFactor T)
  rw [div_div] at H;apply H.congr;intro n
  simp only [pulseProb,unitPulse,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),inv_pow,←pulse_norm,count];ring

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.pulse_norm
#print axioms LQG.Phenomenology.ClockReturn.Front.normalized_pulse_born
