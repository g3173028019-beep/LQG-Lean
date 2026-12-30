import LQG.Geometry.CoherentPositiveMass
import LQG.Geometry.CoherentErrorMoment

namespace LQG.Geometry.CoherentSaddleTwoSided
noncomputable section
open Real Matrix MeasureTheory
open LQG.Kinematics.Graph LQG.SpinFoam.Edge
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.CoherentSaddleError LQG.Geometry.CoherentErrorMoment LQG.Geometry.CoherentPositiveMass
open LQG.Geometry.CoherentSaddleRate (cap packet_norm_rate)

def lowerConstant : ℝ := 1/(768*Real.pi^3)

theorem lowerConstant_pos : 0<lowerConstant := by unfold lowerConstant;positivity

def normSqPacket (n:ℕ) : ℝ := (star (packet (pairedSpins n n) dirs) ⬝ᵥpacket (pairedSpins n n) dirs).re

def positiveIntegral (n:ℕ) : ℝ := ∫g:SU2,amplitude g^n ∂H

theorem scale_error {k:ℕ} (hk:0<k) :
    (Real.sqrt (k+1:ℝ))^3*(positiveIntegral (k+1)-normSqPacket (k+1))≤128*momentCap/Real.sqrt (k:ℝ) := by
  let s:=Real.sqrt (k:ℝ)
  let t:=Real.sqrt (k+1:ℝ)
  have hkR:0<(k:ℝ) := by exact_mod_cast hk
  have h1 : (1:ℝ)≤ k := by exact_mod_cast hk
  have hs : 0<s := Real.sqrt_pos.mpr hkR
  have ht : 0≤ t := Real.sqrt_nonneg _
  have hsq : s^2=(k:ℝ) := Real.sq_sqrt hkR.le
  have htq : t^2=(k+1:ℝ) := Real.sq_sqrt (by positivity)
  have ht2 : t≤2*s := by
    apply (sq_le_sq₀ ht (by positivity)).mp
    rw [htq,mul_pow,hsq]
    linarith only [h1,hkR]
  have ht3 : t^3≤8*s^3 := by
    have h:=pow_le_pow_left₀ ht ht2 3
    convert h using 1
    ring
  have he : (k+1:ℝ)≤2*(k:ℝ) := by linarith only [h1]
  have hC := momentCap_nonneg
  have hk3 : 0<(k:ℝ)^3 := by positivity
  have hE : 0≤8*(k+1:ℝ)*(momentCap/(k:ℝ)^3) := by positivity
  have hE' : 8*(k+1:ℝ)*(momentCap/(k:ℝ)^3)≤16*(k:ℝ)*(momentCap/(k:ℝ)^3) := by
    have hh:=mul_le_mul_of_nonneg_right he (show 0≤8*(momentCap/(k:ℝ)^3) by positivity)
    nlinarith only [hh]
  change t^3*(positiveIntegral (k+1)-normSqPacket (k+1))≤128*momentCap/s
  calc
    _ ≤ t^3*(8*(k+1:ℝ)*(momentCap/(k:ℝ)^3)) := mul_le_mul_of_nonneg_left (cancellation_bound hk) (pow_nonneg ht 3)
    _ ≤ (8*s^3)*(8*(k+1:ℝ)*(momentCap/(k:ℝ)^3)) := mul_le_mul_of_nonneg_right ht3 hE
    _ ≤ (8*s^3)*(16*(k:ℝ)*(momentCap/(k:ℝ)^3)) := mul_le_mul_of_nonneg_left hE' (by positivity)
    _ = _ := by rw [←hsq];field_simp [hs.ne'];ring

theorem eventual_two_sided : ∃N:ℕ,∀k:ℕ,N≤ k→
    lowerConstant/2≤(Real.sqrt (k+1:ℝ))^3*normSqPacket (k+1) ∧
    (Real.sqrt (k+1:ℝ))^3*normSqPacket (k+1)≤ cap := by
  let b:=256*momentCap/lowerConstant
  have hb : 0≤ b := div_nonneg (mul_nonneg (by norm_num) momentCap_nonneg) lowerConstant_pos.le
  obtain ⟨m,hm⟩:=exists_nat_ge (b^2)
  refine ⟨m+1,?_⟩
  intro k hk
  have h0 : 0<k := by omega
  have hkR:0<(k:ℝ) := by exact_mod_cast h0
  let s:=Real.sqrt (k:ℝ)
  have hs : 0<s := Real.sqrt_pos.mpr hkR
  have hm' : b^2≤(k:ℝ) := hm.trans (by exact_mod_cast (show m≤ k by omega))
  have hb' : b ≤ s := by
    apply (sq_le_sq₀ hb hs.le).mp
    rw [show s^2=(k:ℝ) from Real.sq_sqrt hkR.le]
    exact hm'
  have hB : 256*momentCap≤ s*lowerConstant := (div_le_iff₀ lowerConstant_pos).mp hb'
  have herr : 128*momentCap/s≤ lowerConstant/2 := by
    apply (div_le_iff₀ hs).mpr
    nlinarith only [hB]
  have hcan := (scale_error h0).trans herr
  rw [mul_sub] at hcan
  have hpos : lowerConstant≤(Real.sqrt (k+1:ℝ))^3*positiveIntegral (k+1) := by
    simpa only [lowerConstant,positiveIntegral,Nat.cast_succ] using positive_mass (n:=k+1) (Nat.succ_pos k)
  refine ⟨?_,?_⟩
  · linarith only [hcan,hpos]
  · simpa only [normSqPacket,Nat.cast_succ] using packet_norm_rate (n:=k+1) (Nat.succ_pos k)

#print axioms scale_error
#print axioms eventual_two_sided
end
end LQG.Geometry.CoherentSaddleTwoSided
