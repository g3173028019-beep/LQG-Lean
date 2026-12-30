import LQG.Geometry.CoherentSaddleRate
import LQG.Geometry.GeneralCoherentEnvelope
namespace LQG.Geometry.GeneralHaarMoments
noncomputable section
open Real Set MeasureTheory Filter Matrix
open scoped Interval Topology
open LQG.Kinematics.Graph
open LQG.Continuum.MatrixClass (su2HalfTr canonical_half_circle continuous_su2HalfTr)
open LQG.Geometry.GeneralCoherentEnvelope (FrameLower envelope equalSpins packet_upper)
open LQG.Geometry.GeneralCoherentHaar (packet)
def beta (γ:ℝ) := (γ/2)*(2/Real.pi)^2
def weighted (γ:ℝ) (p k:ℕ) (a:ℝ) := (Real.sqrt (1-a^2))^p*Real.exp (-(γ/2)*(k:ℝ)*(1-a^2))
def radial (γ:ℝ) (p k:ℕ) (t:ℝ) := Real.sin t^(p+2)*Real.exp (-(γ/2)*(k:ℝ)*Real.sin t^2)
def scaled (γ:ℝ) (p k:ℕ) (t:ℝ) := t^(p+2)*Real.exp (-beta γ*(k:ℝ)*t^2)
def gaussian (γ:ℝ) (p:ℕ) (t:ℝ) := t^(p+2)*Real.exp (-beta γ*t^2)
def momentCap (γ:ℝ) (p:ℕ) := (4/Real.pi)*∫ t in Ioi (0:ℝ),gaussian γ p t

theorem weighted_cont (γ:ℝ) (p k:ℕ) : Continuous (weighted γ p k) := by unfold weighted;fun_prop
theorem radial_cont (γ:ℝ) (p k:ℕ) : Continuous (radial γ p k) := by unfold radial;fun_prop

theorem gaussian_integrable {γ:ℝ} (hg:0<γ) (p:ℕ) : IntegrableOn (gaussian γ p) (Ioi (0:ℝ)) := by
  have hβ:0<beta γ := by unfold beta; positivity
  have hp:(-1:ℝ)<((p+2:ℕ):ℝ) := by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  unfold gaussian
  simpa only [Real.rpow_natCast] using integrableOn_rpow_mul_exp_neg_mul_sq hβ hp

theorem gaussian_nonneg (γ:ℝ) (p:ℕ) {t:ℝ} (ht:0 ≤ t) : 0 ≤ gaussian γ p t := by unfold gaussian;positivity

theorem cap_nonneg (γ:ℝ) (p:ℕ) : 0 ≤ momentCap γ p := by
  unfold momentCap
  apply mul_nonneg (by positivity)
  exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht=>gaussian_nonneg γ p ht.le))

theorem weighted_to_radial (γ:ℝ) (p k:ℕ) : (∫g:SU2,weighted γ p k (su2HalfTr g) ∂H)=(2/Real.pi)*∫t in (0:ℝ)..Real.pi,radial γ p k t := by
  rw [canonical_half_circle _ (weighted_cont γ p k)]
  apply congrArg ((2/Real.pi) * ·)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le Real.pi_nonneg] at ht
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  unfold weighted radial
  dsimp only
  have h : 1-Real.cos t^2=Real.sin t^2 := by linarith only [Real.sin_sq_add_cos_sq t]
  rw [h,Real.sqrt_sq hsin,pow_add]
  ring

theorem radial_split (γ:ℝ) (p k:ℕ) : (∫t in (0:ℝ)..Real.pi,radial γ p k t)=2*∫t in (0:ℝ)..Real.pi/2,radial γ p k t := by
  have hsub:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi/2) (radial γ p k) Real.pi
  rw [show Real.pi-Real.pi/2=Real.pi/2 by ring,sub_zero] at hsub
  have h : (∫t in Real.pi/2..Real.pi,radial γ p k t)=(∫t in (0:ℝ)..Real.pi/2,radial γ p k t) := by
    rw [←hsub];apply intervalIntegral.integral_congr;intro t _;simp [radial,Real.sin_pi_sub]
  rw [←intervalIntegral.integral_add_adjacent_intervals ((radial_cont γ p k).intervalIntegrable 0 _) ((radial_cont γ p k).intervalIntegrable _ _),h]
  ring

theorem radial_le_scaled {γ:ℝ} (hg:0 ≤ γ) (p k:ℕ) {t:ℝ} (h0:0 ≤ t) (h1:t ≤ Real.pi/2) : radial γ p k t ≤ scaled γ p k t := by
  have ha : 0 ≤ 2/Real.pi*t := by positivity
  have hl:=Real.mul_le_sin h0 h1
  have hb : 0 ≤ Real.sin t := ha.trans hl
  have hs:=pow_le_pow_left₀ ha hl 2
  have hu:=pow_le_pow_left₀ hb (Real.sin_le h0) (p+2)
  have hc : 0 ≤ (γ/2)*(k:ℝ) := by positivity
  have he : Real.exp (-(γ/2)*(k:ℝ)*Real.sin t^2) ≤ Real.exp (-beta γ*(k:ℝ)*t^2) := by
    apply Real.exp_le_exp.mpr
    unfold beta
    calc
      _ = -((γ/2)*(k:ℝ))*Real.sin t^2 := by ring
      _ ≤ -((γ/2)*(k:ℝ))*(2/Real.pi*t)^2 := mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hc)
      _ = _ := by ring
  unfold radial scaled
  exact mul_le_mul hu he (Real.exp_nonneg _) (pow_nonneg h0 _)

theorem scaled_change (γ:ℝ) (p:ℕ) {k:ℕ} (hk:0<k) :
    (Real.sqrt (k:ℝ))^(p+3)*(∫t in (0:ℝ)..Real.pi/2,scaled γ p k t)=∫y in (0:ℝ)..Real.sqrt (k:ℝ)*(Real.pi/2),gaussian γ p y := by
  let s:=Real.sqrt (k:ℝ)
  have hsq : s^2=(k:ℝ) := Real.sq_sqrt (by positivity)
  have h (t:ℝ) : s^(p+2)*scaled γ p k t=gaussian γ p (s*t) := by
    unfold scaled gaussian
    have he : -beta γ*(k:ℝ)*t^2 = -beta γ*(s*t)^2 := by rw [mul_pow,hsq];ring
    rw [he,mul_pow]
    ring
  change s^(p+3)*(∫t in (0:ℝ)..Real.pi/2,scaled γ p k t)=_
  calc
    _ = s*(s^(p+2)*∫t in (0:ℝ)..Real.pi/2,scaled γ p k t) := by rw [show p+3=(p+2)+1 by omega,pow_succ];ring
    _ = s*(∫t in (0:ℝ)..Real.pi/2,s^(p+2)*scaled γ p k t) := by rw [intervalIntegral.integral_const_mul]
    _ = s*(∫t in (0:ℝ)..Real.pi/2,gaussian γ p (s*t)) := by simp_rw [h]
    _ = _ := by simpa only [smul_eq_mul,mul_zero] using intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=Real.pi/2) (gaussian γ p) s

theorem weighted_mass {γ:ℝ} (hg:0<γ) (p:ℕ) {k:ℕ} (hk:0<k) : (Real.sqrt (k:ℝ))^(p+3)*(∫g:SU2,weighted γ p k (su2HalfTr g) ∂H) ≤ momentCap γ p := by
  rw [weighted_to_radial,radial_split]
  have hs : Continuous (scaled γ p k) := by unfold scaled;fun_prop
  have hcmp : (∫t in (0:ℝ)..Real.pi/2,radial γ p k t) ≤ ∫t in (0:ℝ)..Real.pi/2,scaled γ p k t := by
    apply intervalIntegral.integral_mono_on (by positivity) ((radial_cont γ p k).intervalIntegrable _ _) (hs.intervalIntegrable _ _)
    intro t ht;exact radial_le_scaled hg.le p k ht.1 ht.2
  have hm : (Real.sqrt (k:ℝ))^(p+3)*(∫t in (0:ℝ)..Real.pi/2,scaled γ p k t) ≤ ∫t in Ioi (0:ℝ),gaussian γ p t := by
    rw [scaled_change γ p hk,intervalIntegral.integral_of_le (by positivity)]
    apply setIntegral_mono_set (gaussian_integrable hg p) (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht=>gaussian_nonneg γ p ht.le))
    exact Eventually.of_forall (fun t ht=>ht.1)
  calc
    _ = (4/Real.pi)*((Real.sqrt (k:ℝ))^(p+3)*(∫t in (0:ℝ)..Real.pi/2,radial γ p k t)) := by ring
    _ ≤ (4/Real.pi)*((Real.sqrt (k:ℝ))^(p+3)*(∫t in (0:ℝ)..Real.pi/2,scaled γ p k t)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcmp (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

theorem weighted_rate {γ:ℝ} (hg:0<γ) (p:ℕ) {k:ℕ} (hk:0<k) : (∫g:SU2,weighted γ p k (su2HalfTr g) ∂H) ≤ momentCap γ p/(Real.sqrt (k:ℝ))^(p+3) := by
  have hkR:0<(k:ℝ) := by exact_mod_cast hk
  apply (le_div_iff₀ (show 0<(Real.sqrt (k:ℝ))^(p+3) by positivity)).mpr
  rw [mul_comm];exact weighted_mass hg p hk

theorem packet_rate {ι:Type} [Fintype ι] [DecidableEq ι] (u:ι→SU2) {γ:ℝ} (hg:0<γ) (hf:FrameLower u γ) {n:ℕ} (hn:0<n) : (Real.sqrt (n:ℝ))^3*(star (packet (equalSpins n) u) ⬝ᵥpacket (equalSpins n) u).re ≤ momentCap γ 0 := by
  have hh:=packet_upper u γ hf n
  have hm:=weighted_mass hg 0 hn
  rw [weighted_to_radial] at hm
  have e (t:ℝ) : envelope γ n (Real.cos t)*Real.sin t^2=radial γ 0 n t := by
    unfold envelope radial
    have h : 1-Real.cos t^2=Real.sin t^2 := by linarith only [Real.sin_sq_add_cos_sq t]
    rw [h]
    simp only [zero_add];ring
  simp_rw [e] at hh
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans hm
#print axioms weighted_mass
#print axioms weighted_rate
#print axioms packet_rate
end
end LQG.Geometry.GeneralHaarMoments
