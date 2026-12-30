import LQG.Geometry.CoherentSaddleRate
import LQG.Geometry.CoherentSaddleError

namespace LQG.Geometry.CoherentErrorMoment
noncomputable section
open Real Set MeasureTheory Filter Matrix
open scoped Interval Topology
open LQG.Kinematics.Graph LQG.SpinFoam.Edge
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.CoherentSaddleEnvelope LQG.Geometry.CoherentSaddlePhase LQG.Geometry.CoherentSaddleError
open LQG.Geometry.CoherentSaddleRate (gamma gamma_pos)
open LQG.Continuum.MatrixClass (su2HalfTr canonical_half_circle continuous_su2HalfTr)

def weighted (k:ℕ) (a:ℝ) : ℝ := (Real.sqrt (1-a^2))^3*Real.exp (-(10/9)*(k:ℝ)*(1-a^2))
def errRadial (k:ℕ) (t:ℝ) : ℝ := Real.sin t^5*Real.exp (-(10/9)*(k:ℝ)*Real.sin t^2)
def scaled (k:ℕ) (t:ℝ) : ℝ := t^5*Real.exp (-gamma*(k:ℝ)*t^2)
def gaussian (t:ℝ) : ℝ := t^5*Real.exp (-gamma*t^2)
def momentCap : ℝ := (4/Real.pi)*∫ t in Ioi (0:ℝ),gaussian t

theorem weighted_cont (k:ℕ) : Continuous (weighted k) := by unfold weighted;fun_prop

theorem radial_cont (k:ℕ) : Continuous (errRadial k) := by unfold errRadial;fun_prop

theorem gaussian_integrable : IntegrableOn gaussian (Ioi (0:ℝ)) := by
  unfold gaussian
  simpa only [show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast] using integrableOn_rpow_mul_exp_neg_mul_sq gamma_pos (by norm_num:(-1:ℝ)<5)

theorem gaussian_nonneg {t:ℝ} (ht:0≤t) : 0≤gaussian t := by unfold gaussian;positivity

theorem momentCap_nonneg : 0≤ momentCap := by
  unfold momentCap
  apply mul_nonneg (by positivity)
  exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht=>gaussian_nonneg ht.le))

theorem weighted_to_radial (k:ℕ) : (∫g:SU2,weighted k (su2HalfTr g) ∂H)=(2/Real.pi)*∫t in (0:ℝ)..Real.pi,errRadial k t := by
  rw [canonical_half_circle _ (weighted_cont k)]
  apply congrArg ((2/Real.pi) * ·)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le Real.pi_nonneg] at ht
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  unfold weighted errRadial
  dsimp only
  have h : 1-Real.cos t^2=Real.sin t^2 := by linarith only [Real.sin_sq_add_cos_sq t]
  rw [h,Real.sqrt_sq hsin]
  ring

theorem radial_split (k:ℕ) : (∫t in (0:ℝ)..Real.pi,errRadial k t)=2*∫t in (0:ℝ)..Real.pi/2,errRadial k t := by
  have hsub:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi/2) (errRadial k) Real.pi
  rw [show Real.pi-Real.pi/2=Real.pi/2 by ring,sub_zero] at hsub
  have h : (∫t in Real.pi/2..Real.pi,errRadial k t)=(∫t in (0:ℝ)..Real.pi/2,errRadial k t) := by
    rw [←hsub];apply intervalIntegral.integral_congr;intro t _;simp [errRadial,Real.sin_pi_sub]
  rw [←intervalIntegral.integral_add_adjacent_intervals ((radial_cont k).intervalIntegrable 0 _) ((radial_cont k).intervalIntegrable _ _),h]
  ring

theorem radial_le_scaled (k:ℕ) {t:ℝ} (h0:0≤t) (h1:t≤Real.pi/2) : errRadial k t ≤ scaled k t := by
  have ha : 0≤2/Real.pi*t := by positivity
  have hl:=Real.mul_le_sin h0 h1
  have hb : 0≤Real.sin t := ha.trans hl
  have hs:=pow_le_pow_left₀ ha hl 2
  have hu:=pow_le_pow_left₀ hb (Real.sin_le h0) 5
  have hc : 0≤(10/9:ℝ)*(k:ℝ) := by positivity
  have he : Real.exp (-(10/9)*(k:ℝ)*Real.sin t^2)≤Real.exp (-gamma*(k:ℝ)*t^2) := by
    apply Real.exp_le_exp.mpr
    unfold gamma
    calc
      _ = -((10/9:ℝ)*(k:ℝ))*Real.sin t^2 := by ring
      _ ≤ -((10/9:ℝ)*(k:ℝ))*(2/Real.pi*t)^2 := mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hc)
      _ = _ := by ring
  unfold errRadial scaled
  exact mul_le_mul hu he (Real.exp_nonneg _) (pow_nonneg h0 5)

theorem scaled_change {k:ℕ} (hk:0<k) :
    (k:ℝ)^3*(∫t in (0:ℝ)..Real.pi/2,scaled k t)=∫y in (0:ℝ)..Real.sqrt (k:ℝ)*(Real.pi/2),gaussian y := by
  let s:=Real.sqrt (k:ℝ)
  have hs:0<s := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hsq : s^2=(k:ℝ) := Real.sq_sqrt (by positivity)
  have h (t:ℝ) : s^5*scaled k t=gaussian (s*t) := by
    unfold scaled gaussian
    have he : -gamma*(k:ℝ)*t^2 = -gamma*(s*t)^2 := by rw [mul_pow,hsq];ring
    rw [he,mul_pow]
    ring
  calc
    _ = s*(s^5*∫t in (0:ℝ)..Real.pi/2,scaled k t) := by rw [←hsq];ring
    _ = s*(∫t in (0:ℝ)..Real.pi/2,s^5*scaled k t) := by rw [intervalIntegral.integral_const_mul]
    _ = s*(∫t in (0:ℝ)..Real.pi/2,gaussian (s*t)) := by simp_rw [h]
    _ = _ := by simpa only [smul_eq_mul,mul_zero] using intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=Real.pi/2) gaussian s

theorem weighted_mass {k:ℕ} (hk:0<k) : (k:ℝ)^3*(∫g:SU2,weighted k (su2HalfTr g) ∂H)≤ momentCap := by
  rw [weighted_to_radial,radial_split]
  have hs : Continuous (scaled k) := by unfold scaled;fun_prop
  have hcmp : (∫t in (0:ℝ)..Real.pi/2,errRadial k t)≤∫t in (0:ℝ)..Real.pi/2,scaled k t := by
    apply intervalIntegral.integral_mono_on (by positivity) ((radial_cont k).intervalIntegrable _ _) (hs.intervalIntegrable _ _)
    intro t ht;exact radial_le_scaled k ht.1 ht.2
  have hm : (k:ℝ)^3*(∫t in (0:ℝ)..Real.pi/2,scaled k t)≤∫t in Ioi (0:ℝ),gaussian t := by
    rw [scaled_change hk,intervalIntegral.integral_of_le (by positivity)]
    apply setIntegral_mono_set gaussian_integrable
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht=>gaussian_nonneg ht.le))
    exact Eventually.of_forall (fun t ht=>ht.1)
  calc
    _ = (4/Real.pi)*((k:ℝ)^3*(∫t in (0:ℝ)..Real.pi/2,errRadial k t)) := by ring
    _ ≤ (4/Real.pi)*((k:ℝ)^3*(∫t in (0:ℝ)..Real.pi/2,scaled k t)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcmp (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

theorem weighted_rate {k:ℕ} (hk:0<k) : (∫g:SU2,weighted k (su2HalfTr g) ∂H)≤ momentCap/(k:ℝ)^3 := by
  have hkR:0<(k:ℝ) := by exact_mod_cast hk
  apply (le_div_iff₀ (show 0<(k:ℝ)^3 by positivity)).mpr
  rw [mul_comm];exact weighted_mass hk

theorem cancellation_bound {k:ℕ} (hk:0<k) :
    (∫g:SU2,amplitude g^(k+1) ∂H)-(star (packet (pairedSpins (k+1) (k+1)) dirs) ⬝ᵥpacket (pairedSpins (k+1) (k+1)) dirs).re ≤
      8*(k+1:ℝ)*(momentCap/(k:ℝ)^3) := by
  have ha:Continuous amplitude := by unfold amplitude base;exact continuous_const.max (Complex.continuous_re.comp (kernel_cont _ _))
  have hi : Integrable (fun g:SU2=>amplitude g^(k+1)) H := (ha.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let K:=kernel (pairedSpins (k+1) (k+1)) dirs
  have hK : Integrable K H := (kernel_cont _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW : Integrable (fun g:SU2=>weighted k (su2HalfTr g)) H := ((weighted_cont k).comp continuous_su2HalfTr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [packet_norm_kernel]
  change _ - RCLike.re (∫g,K g ∂H) ≤ _
  rw [←integral_re hK,←integral_sub hi hK.re]
  calc
    _ ≤ ∫g:SU2,8*(k+1:ℝ)*weighted k (su2HalfTr g) ∂H := by
      apply integral_mono (hi.sub hK.re) (hW.const_mul _)
      intro g
      change amplitude g^(k+1)-(K g).re≤_
      have h := real_error k g
      simpa only [K,weighted,radius,loss,←mul_assoc] using h
    _ = 8*(k+1:ℝ)*(∫g:SU2,weighted k (su2HalfTr g) ∂H) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_rate hk) (by positivity)

#print axioms weighted_mass
#print axioms cancellation_bound
end
end LQG.Geometry.CoherentErrorMoment
