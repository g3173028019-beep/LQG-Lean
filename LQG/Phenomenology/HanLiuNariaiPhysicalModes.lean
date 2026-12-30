import Std

/-! Finite algebra for exact physical radial modes of the covariant
Han-Liu Nariai stationary branch, and constrained decay spectrum. -/
namespace LQG.Phenomenology.HanLiuNariaiPhysicalModes
open Std Lean.Grind

theorem constrained_damping (h B L : Rat) (hl : L=-h-B) :
    L+B= -h := by grind

/-- d² times the mass coefficient after imposing the radial constraint. -/
theorem physical_mass_reduction (cu cv W H R : Rat)
    (hR : W*H=R) :
    (cv-cu)*R+(cv-cu)*W*W*cv-H*W*cv-W*W*cv*cv
      = -cu*(R+W*W*cv) := by grind

theorem constraint_forcing (W cu cv : Rat) :
    (cv-cu)*W*cv-W*cv*cv= -W*cv*cu := by grind

theorem positive_mass_and_underdamping_margin :
    (665/1000:Rat)*(19/10)^2*(926/1000)>2 ∧
    (1/16:Rat)<2 := by decide +kernel

theorem massive_mode_shift (h m2 w2 : Rat)
    (hw : w2=m2-h*h/4) :
    w2+h*h/4=m2 := by grind

theorem physical_exponent (h : Rat) :
    (h/2)*2=h := by grind

end LQG.Phenomenology.HanLiuNariaiPhysicalModes
#print axioms LQG.Phenomenology.HanLiuNariaiPhysicalModes.physical_mass_reduction
