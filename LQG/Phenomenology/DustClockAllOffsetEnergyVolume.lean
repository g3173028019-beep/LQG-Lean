import Std
/-! Finite exact algebra behind the original dust-clock LQC
two-orientation lattice Coulomb recurrence and spectral analyticity.
All-offset limiting absorption/domain theorem is analytical. -/
namespace LQG.Phenomenology.DustClockAllOffsetEnergyVolume
open Std Lean.Grind
variable {R : Type} [Field R]

theorem weighted_recurrence (a q E u v : R) :
    (E/q-a)*u-v=E*u/q-a*u-v := by grind

theorem constant_transfer_det (a : R) :
    (-a)*0-(-1)*1=1 := by grind

theorem transfer_det (a E q : R) :
    (E/q-a)*0-(-1)*1=1 := by grind

theorem offdiag_cancellation (l m b c : R) (h : (l-m)*c = -b) :
    b+l*c-c*m=0 := by
  have hx : b+l*c-c*m=b+(l-m)*c := by grind
  rw [hx,h]
  grind

theorem diagonal_flux_identity (l m E k : R) :
    (l-m)*(E*k)=E*((l-m)*k) := by grind

theorem spectral_strip_power (p s c : Rat) (h : 2*s<c*p) (hc:0<c) :
    -(p+1)*c+2*s < -c := by grind

end LQG.Phenomenology.DustClockAllOffsetEnergyVolume
#print axioms LQG.Phenomenology.DustClockAllOffsetEnergyVolume.transfer_det
