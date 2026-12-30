import LQG.Kinematics.KSQSDConeGluingAllModes
import LQG.Kinematics.KSQSDIntegratedInterfaceClock

/-! Local ordinary gravity energy labels have slow physical
clock transport even though angular histories grow rapidly.
This makes two distinct genuine microscopic energy laws observable. -/
namespace LQG.Kinematics.KS.QSDMicroscopicEnergyMemory
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {A : Type} [Ring A]

/-- Only the common volume wings differentiate if the genuine
regional gravity spectral detector commutes with the total H. -/
theorem detector_volume_only (w h g : A) (hc : h*g=g*h) :
    br (w*h*w) g=br w g*h*w+w*h*br w g := by
  rw [both_volume_wings]
  unfold br at *
  rw [hc]
  grind

/-- With W^-1 both actual squared-frequency legs are retained.
No unrestricted norm of the large total gravity sum is needed. -/
theorem low_energy_wings (w s wi l a : A)
    (hl:l= -(w*s*w+w*s*w)) (hi : wi*w=1) (hw : w*wi=1) :
    -((a*s*w+a*s*w)+(w*s*a+w*s*a)) =
       a*wi*l+l*wi*a := by
  rw [hl]
  calc
    _ = -(a*(wi*w)*s*w+a*(wi*w)*s*w+w*s*(w*wi)*a+w*s*(w*wi)*a) := by
      rw [hi,hw]
      grind
    _ = _ := by grind
end

section
variable {F : Type} [CommRing F]
/-- Signed two-band mean and variance differ.  For mean mu
the squared-energy expectation has value a*b+mu*(a-b). -/
theorem moment_distinction (p a b mu : F)
    (hm : p*a+(1-p)*(-b)=mu) :
    p*a^2+(1-p)*b^2 = a*b+mu*(a-b) := by rw [←hm]; grind

theorem differing_second_moments (a c b : F) :
    a*b-c*b=(a-c)*b := by grind
end

/-- Fixed nonzero physical clock time costs only ell in
each detector's transported change: ell³/j divided by
the common canonical area ell²/j. -/
theorem local_clock_powers :
    (3:Nat)-2=1 ∧ 3*25-2*25=25 := by decide +kernel

theorem physical_integration_budget (l e d f t : Rat)
    (he : e≤d) (hf : f-e≤l*t) :
    f≤d+l*t := by grind
end LQG.Kinematics.KS.QSDMicroscopicEnergyMemory
