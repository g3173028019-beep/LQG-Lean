import LQG.Geometry.CoherentSaddleEnvelope
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace LQG.Geometry.CoherentSaddleRate
noncomputable section
open Real Set MeasureTheory Filter Matrix
open LQG.SpinFoam.Edge
open scoped Interval Topology
open LQG.Geometry.CoherentSaddleEnvelope
open LQG.Geometry.CoherentHaarNorm
open LQG.Geometry.NondegenerateCoherentTetra

def gamma : ℝ := (10/9)*(2/Real.pi)^2

theorem gamma_pos : 0<gamma := by unfold gamma; positivity

def gauss (t:ℝ) : ℝ := t^2*Real.exp (-gamma*t^2)
def cap : ℝ := (4/Real.pi)*∫ t in Ioi (0:ℝ),gauss t

theorem gauss_nonneg (t:ℝ) : 0≤gauss t := by unfold gauss;positivity

theorem gauss_integrable : IntegrableOn gauss (Ioi (0:ℝ)) := by
  unfold gauss
  simpa only [Real.rpow_two] using integrableOn_rpow_mul_exp_neg_mul_sq gamma_pos (by norm_num:(-1:ℝ)<2)

theorem cap_nonneg : 0≤cap := by
  unfold cap
  exact mul_nonneg (by positivity) (integral_nonneg gauss_nonneg)

def radial (n:ℕ) (t:ℝ) : ℝ := Real.exp (-(10/9)*(n:ℝ)*Real.sin t^2)*Real.sin t^2

theorem radial_cont (n:ℕ) : Continuous (radial n) := by unfold radial;fun_prop

theorem radial_split (n:ℕ) : (∫t in (0:ℝ)..Real.pi,radial n t)=2*∫t in (0:ℝ)..Real.pi/2,radial n t := by
  have hsub:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi/2) (radial n) Real.pi
  rw [show Real.pi-Real.pi/2=Real.pi/2 by ring,sub_zero] at hsub
  have h : (∫t in Real.pi/2..Real.pi,radial n t)=(∫t in (0:ℝ)..Real.pi/2,radial n t) := by
    rw [←hsub]
    apply intervalIntegral.integral_congr
    intro t _
    simp [radial,Real.sin_pi_sub]
  rw [←intervalIntegral.integral_add_adjacent_intervals ((radial_cont n).intervalIntegrable 0 _) ((radial_cont n).intervalIntegrable _ _),h]
  ring

def scaled (n:ℕ) (t:ℝ) : ℝ := t^2*Real.exp (-gamma*(n:ℝ)*t^2)

theorem radial_le_scaled (n:ℕ) {t:ℝ} (h0:0≤t) (h1:t≤Real.pi/2) : radial n t≤ scaled n t := by
  have ha : 0≤2/Real.pi*t := by positivity
  have hl:=Real.mul_le_sin h0 h1
  have hb : 0≤Real.sin t := ha.trans hl
  have hs:=pow_le_pow_left₀ ha hl 2
  have hu:=pow_le_pow_left₀ hb (Real.sin_le h0) 2
  have hc : 0≤(10/9:ℝ)*(n:ℝ) := by positivity
  have he : Real.exp (-(10/9)*(n:ℝ)*Real.sin t^2)≤Real.exp (-gamma*(n:ℝ)*t^2) := by
    apply Real.exp_le_exp.mpr
    unfold gamma
    calc
      _ = -((10/9:ℝ)*(n:ℝ))*Real.sin t^2 := by ring
      _ ≤ -((10/9:ℝ)*(n:ℝ))*(2/Real.pi*t)^2 := mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hc)
      _ = _ := by ring
  unfold radial scaled
  rw [mul_comm (Real.exp _)]
  exact mul_le_mul hu he (Real.exp_nonneg _) (sq_nonneg _)

theorem scaled_change {n:ℕ} (hn:0<n) :
    (Real.sqrt (n:ℝ))^3*(∫t in (0:ℝ)..Real.pi/2,scaled n t)=∫y in (0:ℝ)..Real.sqrt (n:ℝ)*(Real.pi/2),gauss y := by
  let s:=Real.sqrt (n:ℝ)
  have hs:0<s := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hn' : 0≤(n:ℝ) := by positivity
  have hsq : s^2=(n:ℝ) := Real.sq_sqrt hn'
  have h (t:ℝ) : s^2*scaled n t=gauss (s*t) := by
    unfold scaled gauss
    have he : -gamma*(n:ℝ)*t^2 = -gamma*(s*t)^2 := by rw [mul_pow,hsq];ring
    rw [he,mul_pow,mul_assoc]
  change s^3*(∫t in (0:ℝ)..Real.pi/2,scaled n t)=_
  calc
    _ = s*(s^2*∫t in (0:ℝ)..Real.pi/2,scaled n t) := by ring
    _ = s*(∫t in (0:ℝ)..Real.pi/2,s^2*scaled n t) := by rw [intervalIntegral.integral_const_mul]
    _ = s*(∫t in (0:ℝ)..Real.pi/2,gauss (s*t)) := by simp_rw [h]
    _ = _ := by simpa only [smul_eq_mul,mul_zero] using intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=Real.pi/2) gauss s

theorem scaled_mass {n:ℕ} (hn:0<n) :
    (Real.sqrt (n:ℝ))^3*(∫t in (0:ℝ)..Real.pi/2,scaled n t)≤∫t in Ioi (0:ℝ),gauss t := by
  rw [scaled_change hn,intervalIntegral.integral_of_le (by positivity)]
  apply setIntegral_mono_set gauss_integrable (Eventually.of_forall gauss_nonneg)
  exact Eventually.of_forall (fun y hy=>hy.1)

theorem packet_norm_rate {n:ℕ} (hn:0<n) :
    (Real.sqrt (n:ℝ))^3*(star (packet (pairedSpins n n) dirs) ⬝ᵥpacket (pairedSpins n n) dirs).re≤cap := by
  have h0:=packet_haar_envelope n
  have hf : (fun t:ℝ=>envelope n (Real.cos t)*Real.sin t^2)=radial n := by
    funext t
    unfold envelope radial
    rw [show (1-Real.cos t^2)=Real.sin t^2 by linarith [Real.sin_sq_add_cos_sq t] ]
  change _ ≤ (2/Real.pi)*(∫t in (0:ℝ)..Real.pi,(fun t:ℝ=>envelope n (Real.cos t)*Real.sin t^2) t) at h0
  rw [hf,radial_split] at h0
  have hsc : Continuous (scaled n) := by unfold scaled;fun_prop
  have hcmp : (∫t in (0:ℝ)..Real.pi/2,radial n t)≤∫t in (0:ℝ)..Real.pi/2,scaled n t := by
    apply intervalIntegral.integral_mono_on (by positivity) ((radial_cont n).intervalIntegrable _ _) (hsc.intervalIntegrable _ _)
    intro t ht
    exact radial_le_scaled n ht.1 ht.2
  calc
    _ ≤ (Real.sqrt (n:ℝ))^3*((2/Real.pi)*(2*∫t in (0:ℝ)..Real.pi/2,radial n t)) := mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = (4/Real.pi)*((Real.sqrt (n:ℝ))^3*(∫t in (0:ℝ)..Real.pi/2,radial n t)) := by ring
    _ ≤ (4/Real.pi)*((Real.sqrt (n:ℝ))^3*(∫t in (0:ℝ)..Real.pi/2,scaled n t)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcmp (by positivity)) (by positivity)
    _ ≤ cap := mul_le_mul_of_nonneg_left (scaled_mass hn) (by positivity)

theorem packet_norm_upper {n:ℕ} (hn:0<n) :
    (star (packet (pairedSpins n n) dirs) ⬝ᵥpacket (pairedSpins n n) dirs).re≤cap/(Real.sqrt (n:ℝ))^3 := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  apply (le_div_iff₀ (show 0<(Real.sqrt (n:ℝ))^3 by positivity)).mpr
  rw [mul_comm]
  exact packet_norm_rate hn

#print axioms scaled_change
#print axioms packet_norm_rate
#print axioms packet_norm_upper
end
end LQG.Geometry.CoherentSaddleRate
