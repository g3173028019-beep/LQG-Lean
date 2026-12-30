import Std.Tactic

/-! Physical Kasner scalar time transformation, rather than treating
the three anisotropic frequencies as one common local scale. -/
namespace LQG.Kinematics.KS.KasnerScalarDirectionalFock
open Lean.Grind
variable {R : Type} [CommRing R]

/-- In chi=c^{-1/2} y, d_tau/d_t=c, the first-derivative term
has two opposite contributions, cleared of common 1/2. -/
theorem liouville_velocity_cancel (r inv dc : R) (h:r*inv=1) :
    dc*inv-dc*inv^3*r^2=0 := by
  have h₂ : inv^3*r^2=inv := by
    calc
      inv^3*r^2=inv*(r*inv)^2 := by grind only
      _=inv := by rw [h]; grind only
  grind only

/-- The time-dependent momentum shear does not alter the canonical
two-form of the actual scalar Fourier oscillator. -/
theorem canonical_time_scale (r inv s q p a b : R) (h:r*inv=1) :
    (r*q)*(inv*b+s*a)-(r*a)*(inv*p+s*q)=q*b-a*p := by
  grind only

/-- A common local multiplicative scale would have to reproduce all
directional speed ratios simultaneously. -/
theorem common_scale_ratio (c₁ c₂ d₁ d₂ s : R)
    (h₁:c₁=s*d₁) (h₂:c₂=s*d₂) : c₁*d₂=c₂*d₁ := by
  rw [h₁,h₂]
  grind only

end LQG.Kinematics.KS.KasnerScalarDirectionalFock
