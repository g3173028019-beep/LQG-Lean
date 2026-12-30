import Std.Tactic

/-! Actual cap Wilson response and concentrating zero-level weight for
a smooth integer Dirac flux dipole on the magnetic two-sphere. -/
namespace LQG.Kinematics.KS.MonopoleTransparentPuncture
open Lean.Grind
variable {R : Type} [CommRing R]

/-- a is squared angular core radius and u=r²/(1+r²) the cap area
fraction. The positive zero-mode squared weight is north/south. -/
def north (a u : R) := 1-(1-a)*u
def south (a u : R) := a+(1-a)*u

theorem exact_weight_split (a u : R) :
    north a u + south a u = 1+a := by
  simp only [north,south]; grind

theorem cap_flux_numerator (a u : R) :
   u*(north a u-a*south a u)=(1-a^2)*u*(1-u) := by
  simp only [north,south]; grind only

theorem cap_flux_denominator (a u : R) :
   north a u*south a u = a+(1-a)^2*u*(1-u) := by
  simp only [north,south]; grind only

/-- Exact defect from one entire flux quantum in a fixed intermediate cap. -/
theorem cap_defect (a u : R) :
    north a u*south a u-(1-a^2)*u*(1-u)
      =a*(1-2*(1-a)*u*(1-u)) := by
  simp only [north,south]; grind only

theorem monopole_core_contrast (a : R) :
    north a (0:R)=1 ∧ south a (0:R)=a ∧ north a (1:R)=a ∧ south a (1:R)=1 := by
  simp only [north,south]
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

/-- At the equator flux is 2π(1−a)/(1+a). An exit and entrance
can be indistinguishable in the compact limit but not at finite core. -/
theorem equator_cleared (a : R) :
    (1-a)*(1+a)^2=(1-a^2)*(1+a) := by grind only

theorem equator_example :
    (1-(1/10000:Rat))/(1+1/10000)=9999/10001 := by decide +kernel

end LQG.Kinematics.KS.MonopoleTransparentPuncture
