import LQG.Geometry.GeneralCoherentReadout
import LQG.Geometry.GeneralHaarMoments
import LQG.Geometry.CoherentMomentTransferLimit
namespace LQG.Geometry.GeneralCoherentMomentTransfer
noncomputable section
open Complex Filter MeasureTheory
open scoped Topology
open LQG.Kinematics.Graph
open LQG.Geometry.GeneralCoherentHaar
open LQG.Geometry.GeneralCoherentEnvelope
open LQG.Geometry.GeneralCoherentSaddle (packetNorm eventual_two_sided)
open LQG.Geometry.GeneralCoherentPositiveMass (lowerConstant lowerConstant_pos)
open LQG.Geometry.GeneralCoherentReadout (ratio ratio_diff)
open LQG.Geometry.GeneralHaarMoments (weighted weighted_cont weighted_rate momentCap cap_nonneg)
open LQG.Geometry.CoherentSaddleEnvelope (loss)
open LQG.Geometry.CoherentSaddlePhase (radius radius_nonneg)
open LQG.Continuum.MatrixClass (su2HalfTr continuous_su2HalfTr)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def errorCap (γ C D:ℝ) := C*momentCap γ 0+D*momentCap γ 1

theorem errorCap_nonneg (γ:ℝ) {C D:ℝ} (hC:0 ≤ C) (hD:0 ≤ D) : 0 ≤ errorCap γ C D := by unfold errorCap;positivity [cap_nonneg γ 0,cap_nonneg γ 1]

theorem integral_rate (u:ι→SU2) {γ:ℝ} (hg:0<γ) (hframe:FrameLower u γ) {n shift:ℕ} (hn:0<n) (hs:0<shift)
    {f:SU2→ℂ} (hf:Continuous f) {C D:ℝ} (hC:0 ≤ C) (hD:0 ≤ D) (he:∀g:SU2,‖f g‖ ≤ C/(n+shift:ℝ)+D*radius g) :
    ‖∫g:SU2,f g*kernel (equalSpins n) u g ∂H‖ ≤ errorCap γ C D/(n:ℝ)^2 := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hsR : (1:ℝ) ≤ shift := by exact_mod_cast hs
  let s:=Real.sqrt (n:ℝ)
  have hsp:0<s := Real.sqrt_pos.mpr hnR
  have hsq:s^2=(n:ℝ):=Real.sq_sqrt hnR.le
  have hsn : s ≤ (n+shift:ℝ) := by
    apply (sq_le_sq₀ hsp.le (by positivity)).mp
    rw [hsq]
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [hnR,hsR,h1,sq_nonneg ((n:ℝ)+(shift:ℝ)-1)]
  have hI : Integrable (fun g:SU2=>f g*kernel (equalSpins n) u g) H := (hf.mul (kernel_cont _ _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE : Integrable (fun g:SU2=>weighted γ 0 n (su2HalfTr g)) H := ((weighted_cont γ 0 n).comp continuous_su2HalfTr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF : Integrable (fun g:SU2=>weighted γ 1 n (su2HalfTr g)) H := ((weighted_cont γ 1 n).comp continuous_su2HalfTr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : (∫g:SU2,‖f g*kernel (equalSpins n) u g‖ ∂H) ≤ ∫g:SU2,(C/(n+shift:ℝ))*weighted γ 0 n (su2HalfTr g)+D*weighted γ 1 n (su2HalfTr g) ∂H := by
    apply integral_mono hI.norm ((hE.const_mul _).add (hF.const_mul _))
    intro g
    change ‖f g*kernel (equalSpins n) u g‖ ≤ _
    rw [norm_mul]
    have h:=mul_le_mul (he g) (kernel_envelope u γ hframe n g) (norm_nonneg _) (by positivity [radius_nonneg g])
    simpa only [Pi.add_apply,weighted,pow_zero,pow_one,one_mul,loss,radius,add_mul,mul_assoc] using h
  calc
    _ ≤ ∫g:SU2,‖f g*kernel (equalSpins n) u g‖ ∂H := norm_integral_le_integral_norm _
    _ ≤ _ := hsum
    _=(C/(n+shift:ℝ))*(∫g:SU2,weighted γ 0 n (su2HalfTr g) ∂H)+D*(∫g:SU2,weighted γ 1 n (su2HalfTr g) ∂H) := by rw [integral_add (hE.const_mul _) (hF.const_mul _),integral_const_mul,integral_const_mul]
    _ ≤ (C/(n+shift:ℝ))*(momentCap γ 0/s^3)+D*(momentCap γ 1/s^4) := add_le_add (mul_le_mul_of_nonneg_left (weighted_rate hg 0 hn) (by positivity)) (mul_le_mul_of_nonneg_left (weighted_rate hg 1 hn) hD)
    _ ≤ (C/s)*(momentCap γ 0/s^3)+D*(momentCap γ 1/s^4) := add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC hsp hsn) (show 0 ≤ momentCap γ 0/s^3 by positivity [cap_nonneg γ 0])) le_rfl
    _=_ := by unfold errorCap;rw [←hsq];field_simp [hsp.ne'] <;> ring

theorem eventual_ratio_rate (u:ι→SU2) (heven:Even (Fintype.card ι)) (hc:Closed u) {γ:ℝ} (hg:0<γ) (hframe:FrameLower u γ) (shift:ℕ) (hs:0<shift) (F:ℕ→SU2→ℂ) (hF:∀n,Continuous (F n)) (lam:ℂ) {C D:ℝ} (hC:0 ≤ C) (hD:0 ≤ D)
    (he:∀n g,‖F n g-lam*(base u g)^shift‖ ≤ C/(n+shift:ℝ)+D*radius g) : ∃ N:ℕ,∀n:ℕ,N≤n→
      0<packetNorm u (n+shift) ∧ ‖ratio u n shift (F n)-lam‖ ≤ (16*errorCap γ C D/lowerConstant ι)/Real.sqrt (n:ℝ) := by
  obtain ⟨N,hN⟩:=eventual_two_sided u heven hc hg hframe
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hs.ne'
  refine ⟨max N (k+1),?_⟩
  intro n hn
  have hN' : N≤n+k := by omega
  have h0 : 0<n := by omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast h0
  have hkR : ((k:ℝ)+1)≤(n:ℝ) := by exact_mod_cast (show k+1≤ n by omega)
  let s:=Real.sqrt (n:ℝ)
  let t:=Real.sqrt (n+(k+1):ℝ)
  let p:=packetNorm u (n+(k+1))
  let L:=lowerConstant ι
  have hL:0<L:=lowerConstant_pos ι
  have hsp:0<s := Real.sqrt_pos.mpr hnR
  have ht:0 ≤ t := Real.sqrt_nonneg _
  have hsq:s^2=(n:ℝ):=Real.sq_sqrt hnR.le
  have htq:t^2=(n+(k+1):ℝ):=Real.sq_sqrt (by positivity)
  have hlo : L/2 ≤ t^3*p := by
    have h := (hN (n+k) hN').1
    simpa only [L,t,p,Nat.cast_add,Nat.cast_succ,add_assoc] using h
  have hp:0<p := by
    by_contra! h
    have hbad:=mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht 3) h
    linarith only [hbad,hlo,hL]
  refine ⟨hp,?_⟩
  have ht2:t ≤ 2*s := by apply (sq_le_sq₀ ht (by positivity)).mp;rw [htq,mul_pow,hsq];linarith only [hkR,hnR]
  have ht3:t^3 ≤ 8*s^3 := by
    have h:=pow_le_pow_left₀ ht ht2 3
    convert h using 1 <;> ring
  have hInv:p⁻¹ ≤ 2*t^3/L := by
    rw [←one_div];apply (div_le_iff₀ hp).mpr
    have h : L ≤ 2*t^3*p := by linarith only [hlo]
    calc 1=L/L := (div_self hL.ne').symm
         _ ≤ (2*t^3*p)/L := div_le_div_of_nonneg_right h hL.le
         _=_ := by ring
  let f:=fun g:SU2=>F n g-lam*(base u g)^(k+1)
  have hb : Continuous (base u) := by
    have h:base u=kernel (equalSpins 1) u := by funext g;rw [base_power,pow_one]
    rw [h];exact kernel_cont _ _
  have hf : Continuous f := (hF n).sub ((continuous_const : Continuous (fun _ : SU2 => lam)).mul (hb.pow _))
  have hI := integral_rate u hg hframe h0 (Nat.succ_pos k) hf hC hD (he n)
  rw [ratio_diff u n (k+1) hp (F n) (hF n) lam,norm_div,Complex.norm_of_nonneg hp.le]
  change ‖∫g:SU2,f g*kernel (equalSpins n) u g ∂H‖/p ≤ (16*errorCap γ C D/L)/s
  rw [div_eq_mul_inv]
  calc
    _ ≤ (errorCap γ C D/(n:ℝ)^2)*p⁻¹ := mul_le_mul_of_nonneg_right hI (inv_nonneg.mpr hp.le)
    _ ≤ (errorCap γ C D/(n:ℝ)^2)*(2*t^3/L) := mul_le_mul_of_nonneg_left hInv (by positivity [errorCap_nonneg γ hC hD])
    _ ≤ (errorCap γ C D/(n:ℝ)^2)*(16*s^3/L) := by apply mul_le_mul_of_nonneg_left _ (by positivity [errorCap_nonneg γ hC hD]);apply div_le_div_of_nonneg_right _ hL.le;linarith only [ht3]
    _=_ := by rw [←hsq];field_simp [hsp.ne',hL.ne'] <;> ring

theorem ratio_limit (u:ι→SU2) (heven:Even (Fintype.card ι)) (hc:Closed u) {γ:ℝ} (hg:0<γ) (hframe:FrameLower u γ) (shift:ℕ) (hs:0<shift) (F:ℕ→SU2→ℂ) (hF:∀n,Continuous (F n)) (lam:ℂ) {C D:ℝ} (hC:0 ≤ C) (hD:0 ≤ D)
    (he:∀n g,‖F n g-lam*(base u g)^shift‖ ≤ C/(n+shift:ℝ)+D*radius g) : Tendsto (fun n:ℕ=>ratio u n shift (F n)) atTop (𝓝 lam) := by
  obtain ⟨N,h⟩:=eventual_ratio_rate u heven hc hg hframe shift hs F hF lam hC hD he
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall (fun n:ℕ=>norm_nonneg (ratio u n shift (F n)-lam))) _
    (show Tendsto (fun n:ℕ=>(16*errorCap γ C D/lowerConstant ι)/Real.sqrt (n:ℝ)) atTop (𝓝 0) from by
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (16*errorCap γ C D/lowerConstant ι)))
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (h n hn).2
#print axioms integral_rate
#print axioms eventual_ratio_rate
#print axioms ratio_limit
end
end LQG.Geometry.GeneralCoherentMomentTransfer
