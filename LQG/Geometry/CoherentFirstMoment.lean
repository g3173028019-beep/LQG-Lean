import LQG.Geometry.CoherentErrorMoment

namespace LQG.Geometry.CoherentFirstMoment
noncomputable section
open Real MeasureTheory
open scoped Topology Interval
open LQG.Kinematics.Graph
open LQG.Geometry.CoherentSaddleEnvelope LQG.Geometry.CoherentSaddlePhase
open LQG.Geometry.CoherentSaddleRate (cap radial radial_cont radial_split scaled radial_le_scaled scaled_mass cap_nonneg)
open LQG.Geometry.CoherentErrorMoment (weighted weighted_cont weighted_rate momentCap momentCap_nonneg)
open LQG.Continuum.MatrixClass (su2HalfTr continuous_su2HalfTr canonical_half_circle)

def first (n:ℕ) (a:ℝ) := Real.sqrt (1-a^2)*envelope n a

theorem envelope_cont (n:ℕ) : Continuous (envelope n) := by unfold envelope;fun_prop

theorem first_cont (n:ℕ) : Continuous (first n) := by unfold first envelope;fun_prop

theorem envelope_mass {n:ℕ} (hn:0<n) :
    (Real.sqrt (n:ℝ))^3*(∫g:SU2,envelope n (su2HalfTr g) ∂H)≤ cap := by
  rw [canonical_half_circle _ (envelope_cont n)]
  have hf : (fun t:ℝ=>envelope n (Real.cos t)*Real.sin t^2)=radial n := by
    funext t;unfold envelope radial
    have h : 1-Real.cos t^2=Real.sin t^2 := by linarith only [Real.sin_sq_add_cos_sq t]
    rw [h]
  change _ * ((2/Real.pi)*(∫t in (0:ℝ)..Real.pi,(fun t:ℝ=>envelope n (Real.cos t)*Real.sin t^2) t))≤_
  rw [hf,radial_split]
  have hsc : Continuous (scaled n) := by unfold scaled;fun_prop
  have hcmp : (∫t in (0:ℝ)..Real.pi/2,radial n t)≤∫t in (0:ℝ)..Real.pi/2,scaled n t := by
    apply intervalIntegral.integral_mono_on (by positivity) ((radial_cont n).intervalIntegrable _ _) (hsc.intervalIntegrable _ _)
    intro t ht;exact radial_le_scaled n ht.1 ht.2
  calc
    _ = (4/Real.pi)*((Real.sqrt (n:ℝ))^3*(∫t in (0:ℝ)..Real.pi/2,radial n t)) := by ring
    _ ≤ (4/Real.pi)*((Real.sqrt (n:ℝ))^3*(∫t in (0:ℝ)..Real.pi/2,scaled n t)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcmp (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (scaled_mass hn) (by positivity)

theorem envelope_rate {n:ℕ} (hn:0<n) : (∫g:SU2,envelope n (su2HalfTr g) ∂H)≤ cap/(Real.sqrt (n:ℝ))^3 := by
  have hnR:0<(n:ℝ) := by exact_mod_cast hn
  apply (le_div_iff₀ (show 0<(Real.sqrt (n:ℝ))^3 by positivity)).mpr
  rw [mul_comm];exact envelope_mass hn

theorem radius_split {n:ℕ} (hn:0<n) (r:ℝ) (hr:0≤ r) : r≤1/Real.sqrt (n:ℝ)+(n:ℝ)*r^3 := by
  let s:=Real.sqrt (n:ℝ)
  have hnR:0<(n:ℝ) := by exact_mod_cast hn
  have hs:0<s := Real.sqrt_pos.mpr hnR
  have hsq:s^2=(n:ℝ):=Real.sq_sqrt hnR.le
  by_cases h:r≤1/s
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have h1 : 1≤ s*r := by simpa only [mul_comm] using (div_le_iff₀ hs).mp (le_of_lt (lt_of_not_ge h))
    have h2 : 1≤(n:ℝ)*r^2 := by
      have hh := pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) h1 2
      simpa only [one_pow,mul_pow,hsq] using hh
    have h3 := mul_le_mul_of_nonneg_right h2 hr
    have h4 : r≤(n:ℝ)*r^3 := by
      calc
        r=1*r := by ring
        _ ≤ ((n:ℝ)*r^2)*r := h3
        _ = _ := by ring
    exact h4.trans (le_add_of_nonneg_left (by positivity))

theorem first_pointwise {n:ℕ} (hn:0<n) (g:SU2) : first n (su2HalfTr g)≤(1/Real.sqrt (n:ℝ))*envelope n (su2HalfTr g)+(n:ℝ)*weighted n (su2HalfTr g) := by
  have h:=mul_le_mul_of_nonneg_right (radius_split hn (radius g) (radius_nonneg g)) (Real.exp_nonneg (-(10/9)*(n:ℝ)*loss g))
  simpa only [first,envelope,weighted,loss,radius,add_mul,mul_assoc] using h

theorem first_rate {n:ℕ} (hn:0<n) :
    (∫g:SU2,first n (su2HalfTr g) ∂H)≤(cap+momentCap)/(n:ℝ)^2 := by
  have hnR:0<(n:ℝ) := by exact_mod_cast hn
  let s:=Real.sqrt (n:ℝ)
  have hs:0<s := Real.sqrt_pos.mpr hnR
  have hsq:s^2=(n:ℝ):=Real.sq_sqrt hnR.le
  have hF : Integrable (fun g:SU2=>first n (su2HalfTr g)) H := ((first_cont n).comp continuous_su2HalfTr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE : Integrable (fun g:SU2=>envelope n (su2HalfTr g)) H := ((envelope_cont n).comp continuous_su2HalfTr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW : Integrable (fun g:SU2=>weighted n (su2HalfTr g)) H := ((weighted_cont n).comp continuous_su2HalfTr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫g:SU2,(1/s)*envelope n (su2HalfTr g)+(n:ℝ)*weighted n (su2HalfTr g) ∂H := integral_mono hF ((hE.const_mul _).add (hW.const_mul _)) (first_pointwise hn)
    _ = (1/s)*(∫g:SU2,envelope n (su2HalfTr g) ∂H)+(n:ℝ)*(∫g:SU2,weighted n (su2HalfTr g) ∂H) := by rw [integral_add (hE.const_mul _) (hW.const_mul _),integral_const_mul,integral_const_mul]
    _ ≤ (1/s)*(cap/s^3)+(n:ℝ)*(momentCap/(n:ℝ)^3) := add_le_add (mul_le_mul_of_nonneg_left (envelope_rate hn) (by positivity)) (mul_le_mul_of_nonneg_left (weighted_rate hn) (by positivity))
    _ = _ := by rw [←hsq];field_simp [hs.ne'] <;> ring

#print axioms envelope_rate
#print axioms first_rate
end
end LQG.Geometry.CoherentFirstMoment
