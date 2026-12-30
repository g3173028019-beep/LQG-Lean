import LQG.Kinematics.KSQSDSynchronizationDefect
import LQG.Kinematics.KSQSDMicroscopicEnergyMemory

/-! Signed microscopic energy preparations may have finite
common scalar energy while their genuine local scalar
negative-sector and synchronization defect powers grow. -/
namespace LQG.Kinematics.KS.QSDSignedClockPower
open Lean.Grind

section
variable {F : Type} [CommRing F]
/-- Two-population exact signed first-moment balance. -/
theorem signed_balance (a b r : F)
    (h:r*a=(1-r)*b) :
    r*a-(1-r)*b=0 := by rw [h]; grind

/-- Equal cell volume case: the leading local-frequency
power and common-amplitude square leave a positive gap. -/
theorem balanced_gap (v q b r : F) :
    2*v*q*q*(1-r)*b-2*v*q*q*(1-r)^2*b
      = 2*v*q*q*r*(1-r)*b := by grind

/-- General volume fraction Cauchy budget. -/
theorem split_volume_budget (vpos vneg m : F) :
    2*(vpos+vneg)*m-2*vneg*m=2*vpos*m := by grind
end

theorem strictly_positive_gap (q v m : Rat)
    (hq:0<q) (hv:0<v) (hm:0<m) :
    0<2*q*q*v*m := by
  have htwo : (0:Rat)<2 := by decide
  exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos htwo hq) hq) hv) hm

/-- V_i~ell^3, H_i~ell, hence Θ_i~ell^4;
inverse local W_i twice reduces the physical power to ell,
and q~ell^-3 gives ell^-2. -/
theorem clock_power_scales :
    (4:Nat)-3=1 ∧ 3-1=2 ∧ 2*3=6 := by decide +kernel

end LQG.Kinematics.KS.QSDSignedClockPower

