import LQG.Geometry.GeneralHaarMoments
import LQG.Geometry.GeneralCoherentPositiveMass
import LQG.Geometry.GeneralCoherentFrameLower
namespace LQG.Geometry.GeneralCoherentSaddle
noncomputable section
open Real Matrix MeasureTheory
open LQG.Kinematics.Graph
open LQG.Geometry.GeneralCoherentHaar
open LQG.Geometry.GeneralCoherentEnvelope
open LQG.Geometry.GeneralCoherentError
open LQG.Geometry.GeneralCoherentPositiveMass
open LQG.Geometry.GeneralHaarMoments (weighted weighted_cont weighted_rate momentCap cap_nonneg packet_rate)
open LQG.Geometry.GeneralCoherentFrameLower (frame_from_pair)
open LQG.Geometry.CoherentSaddleEnvelope (loss)
open LQG.Geometry.CoherentSaddlePhase (radius)
open LQG.Continuum.MatrixClass (su2HalfTr continuous_su2HalfTr)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def packetNorm (u:ι→SU2) (n:ℕ) : ℝ := (star (packet (equalSpins n) u) ⬝ᵥpacket (equalSpins n) u).re
def positiveIntegral (u:ι→SU2) (n:ℕ) : ℝ := ∫g:SU2,amplitude u g^n ∂H

theorem cancellation_bound (u:ι→SU2) (he:Even (Fintype.card ι)) (hc:Closed u) {γ:ℝ} (hg:0<γ) (hf:FrameLower u γ) {k:ℕ} (hk:0<k) :
    positiveIntegral u (k+1)-packetNorm u (k+1) ≤ errorConstant ι*(k+1:ℝ)*(momentCap γ 3/(Real.sqrt (k:ℝ))^6) := by
  have hi : Integrable (fun g:SU2=>amplitude u g^(k+1)) H := ((amp_cont u).pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let K:=kernel (equalSpins (k+1)) u
  have hK : Integrable K H := (kernel_cont _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW : Integrable (fun g:SU2=>weighted γ 3 k (su2HalfTr g)) H := ((weighted_cont γ 3 k).comp continuous_su2HalfTr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold positiveIntegral packetNorm
  rw [packet_norm]
  change _ - RCLike.re (∫g,K g ∂H) ≤ _
  rw [←integral_re hK,←integral_sub hi hK.re]
  calc
    _ ≤ ∫g:SU2,errorConstant ι*(k+1:ℝ)*weighted γ 3 k (su2HalfTr g) ∂H := by
      apply integral_mono (hi.sub hK.re) (hW.const_mul _)
      intro g
      change amplitude u g^(k+1)-(K g).re ≤ _
      simpa only [K,weighted,radius,loss,←mul_assoc] using real_error u he hc γ hf k g
    _ = errorConstant ι*(k+1:ℝ)*(∫g:SU2,weighted γ 3 k (su2HalfTr g) ∂H) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_rate hg 3 hk) (mul_nonneg (errorConstant_nonneg ι) (by positivity))

theorem scale_error (u:ι→SU2) (he:Even (Fintype.card ι)) (hc:Closed u) {γ:ℝ} (hg:0<γ) (hf:FrameLower u γ) {k:ℕ} (hk:0<k) :
    (Real.sqrt (k+1:ℝ))^3*(positiveIntegral u (k+1)-packetNorm u (k+1)) ≤ 16*errorConstant ι*momentCap γ 3/Real.sqrt (k:ℝ) := by
  let s:=Real.sqrt (k:ℝ)
  let t:=Real.sqrt (k+1:ℝ)
  let C:=errorConstant ι
  let M:=momentCap γ 3
  have hC:0 ≤ C := errorConstant_nonneg ι
  have hM:0 ≤ M := cap_nonneg γ 3
  have hkR:0<(k:ℝ) := by exact_mod_cast hk
  have h1:(1:ℝ) ≤ k := by exact_mod_cast hk
  have hs:0<s := Real.sqrt_pos.mpr hkR
  have ht:0 ≤ t := Real.sqrt_nonneg _
  have hsq:s^2=(k:ℝ) := Real.sq_sqrt hkR.le
  have htq:t^2=(k+1:ℝ) := Real.sq_sqrt (by positivity)
  have ht2:t ≤ 2*s := by
    apply (sq_le_sq₀ ht (by positivity)).mp
    rw [htq,mul_pow,hsq];linarith only [h1,hkR]
  have ht3:t^3 ≤ 8*s^3 := by
    have h:=pow_le_pow_left₀ ht ht2 3
    convert h using 1 <;> ring
  have he1:(k+1:ℝ) ≤ 2*(k:ℝ) := by linarith only [h1]
  have hE:0 ≤ C*(k+1:ℝ)*(M/s^6) := by positivity
  have hE':C*(k+1:ℝ)*(M/s^6) ≤ 2*C*(k:ℝ)*(M/s^6) := by
    have hh:=mul_le_mul_of_nonneg_right he1 (show 0 ≤ C*(M/s^6) by positivity)
    nlinarith only [hh]
  change t^3*(positiveIntegral u (k+1)-packetNorm u (k+1)) ≤ 16*C*M/s
  calc
    _ ≤ t^3*(C*(k+1:ℝ)*(M/s^6)) := mul_le_mul_of_nonneg_left (cancellation_bound u he hc hg hf hk) (pow_nonneg ht 3)
    _ ≤ (8*s^3)*(C*(k+1:ℝ)*(M/s^6)) := mul_le_mul_of_nonneg_right ht3 hE
    _ ≤ (8*s^3)*(2*C*(k:ℝ)*(M/s^6)) := mul_le_mul_of_nonneg_left hE' (by positivity)
    _ = _ := by rw [←hsq];field_simp [hs.ne'];ring

theorem eventual_two_sided (u:ι→SU2) (he:Even (Fintype.card ι)) (hc:Closed u) {γ:ℝ} (hg:0<γ) (hf:FrameLower u γ) : ∃N:ℕ,∀k:ℕ,N≤k→
  lowerConstant ι/2 ≤ (Real.sqrt (k+1:ℝ))^3*packetNorm u (k+1) ∧ (Real.sqrt (k+1:ℝ))^3*packetNorm u (k+1) ≤ momentCap γ 0 := by
  let A:=16*errorConstant ι*momentCap γ 3
  let L:=lowerConstant ι
  have hA:0 ≤ A := by unfold A; positivity [errorConstant_nonneg ι,cap_nonneg γ 3]
  have hL:0<L := lowerConstant_pos ι
  let b:=2*A/L
  have hb:0 ≤ b := by unfold b;positivity
  obtain ⟨m,hm⟩:=exists_nat_ge (b^2)
  refine ⟨m+1,?_⟩
  intro k hk
  have h0:0<k := by omega
  have hkR:0<(k:ℝ) := by exact_mod_cast h0
  let s:=Real.sqrt (k:ℝ)
  have hs:0<s:=Real.sqrt_pos.mpr hkR
  have hm':b^2 ≤ (k:ℝ) := hm.trans (by exact_mod_cast (show m≤k by omega))
  have hb':b ≤ s := by
    apply (sq_le_sq₀ hb hs.le).mp
    rw [show s^2=(k:ℝ) from Real.sq_sqrt hkR.le];exact hm'
  have hB:2*A ≤ s*L := (div_le_iff₀ hL).mp hb'
  have herr:A/s ≤ L/2 := by
    apply (div_le_iff₀ hs).mpr
    nlinarith only [hB]
  have hcan: (Real.sqrt (k+1:ℝ))^3*(positiveIntegral u (k+1)-packetNorm u (k+1)) ≤ L/2 := (scale_error u he hc hg hf h0).trans herr
  rw [mul_sub] at hcan
  have hpos:L ≤ (Real.sqrt (k+1:ℝ))^3*positiveIntegral u (k+1) := by
    simpa only [L,positiveIntegral,Nat.cast_succ] using positive_mass u he (n:=k+1) (Nat.succ_pos k)
  refine ⟨?_,?_⟩
  · change L/2 ≤ _
    linarith only [hcan,hpos]
  · simpa only [packetNorm,Nat.cast_succ] using packet_rate u hg hf (n:=k+1) (Nat.succ_pos k)

theorem nonparallel_two_sided (u:ι→SU2) (he:Even (Fintype.card ι)) (hc:Closed u) (i j:ι) (hij:i≠j) (hd:|normal u i ⬝ᵥnormal u j|<1) : ∃N:ℕ,∀k:ℕ,N≤k→
  lowerConstant ι/2 ≤ (Real.sqrt (k+1:ℝ))^3*packetNorm u (k+1) ∧ (Real.sqrt (k+1:ℝ))^3*packetNorm u (k+1) ≤ momentCap (1-|normal u i ⬝ᵥnormal u j|) 0 := eventual_two_sided u he hc (sub_pos.mpr hd) (frame_from_pair u i j hij)
#print axioms cancellation_bound
#print axioms scale_error
#print axioms eventual_two_sided
#print axioms nonparallel_two_sided
end
end LQG.Geometry.GeneralCoherentSaddle
