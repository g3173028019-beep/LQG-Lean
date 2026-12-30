import LQG.Geometry.CoherentObservableTransfer
import LQG.Geometry.CoherentFirstMoment

namespace LQG.Geometry.CoherentMomentTransferLimit
noncomputable section
open Complex Filter MeasureTheory
open scoped Topology
open LQG.Kinematics.Graph
open LQG.Geometry.CoherentObservableTransfer
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.CoherentSaddleEnvelope (loss envelope kernel_envelope)
open LQG.Geometry.CoherentSaddlePhase (base radius radius_nonneg)
open LQG.Geometry.CoherentSaddleTwoSided
open LQG.Geometry.CoherentNormalizedError (normPacket_pos)
open LQG.Geometry.CoherentFirstMoment (first first_cont first_rate envelope_cont envelope_rate)
open LQG.Geometry.CoherentSaddleRate (cap cap_nonneg)
open LQG.Geometry.CoherentErrorMoment (momentCap momentCap_nonneg)
open LQG.Continuum.MatrixClass (su2HalfTr continuous_su2HalfTr)

def errorCap (C D:ℝ) := C*cap+D*(cap+momentCap)

theorem errorCap_nonneg {C D:ℝ} (hC:0≤ C) (hD:0≤ D) : 0≤ errorCap C D := by unfold errorCap;positivity [cap_nonneg,momentCap_nonneg]

theorem integral_rate {n shift:ℕ} (hn:0<n) (hs:0<shift) {f:SU2→ℂ} (hf:Continuous f) {C D:ℝ} (hC:0≤ C) (hD:0≤ D)
    (he:∀g:SU2,‖f g‖≤ C/(n+shift:ℝ)+D*radius g) : ‖∫g:SU2,f g*kernel (pairedSpins n n) dirs g ∂H‖≤ errorCap C D/(n:ℝ)^2 := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hsR : (1:ℝ)≤ shift := by exact_mod_cast hs
  let s:=Real.sqrt (n:ℝ)
  have hsp:0<s := Real.sqrt_pos.mpr hnR
  have hsq:s^2=(n:ℝ):=Real.sq_sqrt hnR.le
  have hsn : s≤(n+shift:ℝ) := by
    apply (sq_le_sq₀ hsp.le (by positivity)).mp
    rw [hsq]
    have h1 : (1:ℝ)≤ n := by exact_mod_cast hn
    nlinarith only [hnR,hsR,h1,sq_nonneg ((n:ℝ)+(shift:ℝ)-1)]
  have hI : Integrable (fun g:SU2=>f g*kernel (pairedSpins n n) dirs g) H := (hf.mul (kernel_cont _ _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE : Integrable (fun g:SU2=>envelope n (su2HalfTr g)) H := ((envelope_cont n).comp continuous_su2HalfTr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF : Integrable (fun g:SU2=>first n (su2HalfTr g)) H := ((first_cont n).comp continuous_su2HalfTr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : (∫g:SU2,‖f g*kernel (pairedSpins n n) dirs g‖ ∂H)≤∫g:SU2,(C/(n+shift:ℝ))*envelope n (su2HalfTr g)+D*first n (su2HalfTr g) ∂H := by
    apply integral_mono hI.norm ((hE.const_mul _).add (hF.const_mul _))
    intro g
    change ‖f g*kernel (pairedSpins n n) dirs g‖≤(C/(n+shift:ℝ))*envelope n (su2HalfTr g)+D*first n (su2HalfTr g)
    rw [norm_mul]
    have h:=mul_le_mul (he g) (kernel_envelope n g) (norm_nonneg _) (by positivity [radius_nonneg g])
    simpa only [first,envelope,loss,radius,add_mul,mul_assoc] using h
  calc
    _≤∫g:SU2,‖f g*kernel (pairedSpins n n) dirs g‖ ∂H := norm_integral_le_integral_norm _
    _≤_ := hsum
    _=(C/(n+shift:ℝ))*(∫g:SU2,envelope n (su2HalfTr g) ∂H)+D*(∫g:SU2,first n (su2HalfTr g) ∂H) := by rw [integral_add (hE.const_mul _) (hF.const_mul _),integral_const_mul,integral_const_mul]
    _≤(C/(n+shift:ℝ))*(cap/s^3)+D*((cap+momentCap)/(n:ℝ)^2) := add_le_add (mul_le_mul_of_nonneg_left (envelope_rate hn) (by positivity)) (mul_le_mul_of_nonneg_left (first_rate hn) hD)
    _≤(C/s)*(cap/s^3)+D*((cap+momentCap)/(n:ℝ)^2) := add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC hsp hsn) (show 0 ≤ cap/s^3 by positivity [cap_nonneg])) le_rfl
    _=_ := by unfold errorCap;rw [←hsq];field_simp [hsp.ne'] <;> ring

theorem eventual_ratio_rate (shift:ℕ) (hs:0<shift) (F:ℕ→SU2→ℂ) (hF:∀n,Continuous (F n)) (lam:ℂ) {C D:ℝ} (hC:0≤ C) (hD:0≤ D)
    (he:∀n g,‖F n g-lam*(base g)^shift‖≤ C/(n+shift:ℝ)+D*radius g) : ∃ N:ℕ,∀n:ℕ,N≤ n→
      ‖ratio n shift (F n)-lam‖≤(16*errorCap C D/lowerConstant)/Real.sqrt (n:ℝ) := by
  obtain ⟨N,hN⟩:=eventual_two_sided
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hs.ne'
  refine ⟨max N (k+1),?_⟩
  intro n hn
  have hN' : N≤ n+k := by omega
  have h0 : 0<n := by omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast h0
  have hkR : ((k:ℝ)+1)≤(n:ℝ) := by exact_mod_cast (show k+1≤ n by omega)
  let s:=Real.sqrt (n:ℝ)
  let t:=Real.sqrt (n+(k+1):ℝ)
  let p:=normSqPacket (n+(k+1))
  have hsp:0<s := Real.sqrt_pos.mpr hnR
  have ht:0≤ t := Real.sqrt_nonneg _
  have hp:0<p := normPacket_pos _
  have hsq:s^2=(n:ℝ):=Real.sq_sqrt hnR.le
  have htq:t^2=(n+(k+1):ℝ):=Real.sq_sqrt (by positivity)
  have hlo : lowerConstant/2≤ t^3*p := by
    have h := (hN (n+k) hN').1
    simpa only [t,p,Nat.cast_add,Nat.cast_succ,add_assoc] using h
  have ht2:t≤2*s := by apply (sq_le_sq₀ ht (by positivity)).mp;rw [htq,mul_pow,hsq];linarith only [hkR,hnR]
  have ht3:t^3≤8*s^3 := by
    have h:=pow_le_pow_left₀ ht ht2 3
    convert h using 1
    ring
  have hInv:p⁻¹≤2*t^3/lowerConstant := by
    rw [←one_div];apply (div_le_iff₀ hp).mpr
    have h : lowerConstant≤2*t^3*p := by linarith only [hlo]
    calc 1=lowerConstant/lowerConstant := (div_self lowerConstant_pos.ne').symm
         _≤(2*t^3*p)/lowerConstant := div_le_div_of_nonneg_right h lowerConstant_pos.le
         _=_ := by ring
  let f:=fun g:SU2=>F n g-lam*(base g)^(k+1)
  have hb : Continuous (base:SU2→ℂ) := kernel_cont (pairedSpins 1 1) dirs
  have hf : Continuous f := (hF n).sub ((continuous_const : Continuous (fun _ : SU2 => lam)).mul (hb.pow _))
  have hI := integral_rate h0 (Nat.succ_pos k) hf hC hD (he n)
  rw [ratio_diff n (k+1) (F n) (hF n) lam,norm_div,Complex.norm_of_nonneg (normPacket_pos _).le]
  change ‖∫g:SU2,f g*kernel (pairedSpins n n) dirs g ∂H‖/p≤(16*errorCap C D/lowerConstant)/s
  rw [div_eq_mul_inv]
  calc
    _≤(errorCap C D/(n:ℝ)^2)*p⁻¹ := mul_le_mul_of_nonneg_right hI (inv_nonneg.mpr hp.le)
    _≤(errorCap C D/(n:ℝ)^2)*(2*t^3/lowerConstant) := mul_le_mul_of_nonneg_left hInv (by positivity [errorCap_nonneg hC hD])
    _≤(errorCap C D/(n:ℝ)^2)*(16*s^3/lowerConstant) := by apply mul_le_mul_of_nonneg_left _ (by positivity [errorCap_nonneg hC hD]);apply div_le_div_of_nonneg_right _ lowerConstant_pos.le;linarith only [ht3]
    _=_ := by rw [←hsq];field_simp [hsp.ne',lowerConstant_pos.ne'] <;> ring

theorem ratio_limit (shift:ℕ) (hs:0<shift) (F:ℕ→SU2→ℂ) (hF:∀n,Continuous (F n)) (lam:ℂ) {C D:ℝ} (hC:0≤ C) (hD:0≤ D)
    (he:∀n g,‖F n g-lam*(base g)^shift‖≤ C/(n+shift:ℝ)+D*radius g) : Tendsto (fun n:ℕ=>ratio n shift (F n)) atTop (𝓝 lam) := by
  obtain ⟨N,h⟩:=eventual_ratio_rate shift hs F hF lam hC hD he
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall (fun n:ℕ=>norm_nonneg (ratio n shift (F n)-lam))) _
    (show Tendsto (fun n:ℕ=>(16*errorCap C D/lowerConstant)/Real.sqrt (n:ℝ)) atTop (𝓝 0) from by
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (16*errorCap C D/lowerConstant)))
  filter_upwards [eventually_ge_atTop N] with n hn
  exact h n hn

#print axioms integral_rate
#print axioms eventual_ratio_rate
#print axioms ratio_limit
end
end LQG.Geometry.CoherentMomentTransferLimit
