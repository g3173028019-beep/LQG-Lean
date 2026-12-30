import Std.Tactic

/-! Local vacuum evolution and the first tidal correction to the
equal-shear massless Hadamard comparison on two genuine CMC slices. -/
namespace LQG.Kinematics.KS.HadamardCMCTide
open Lean.Grind
variable {R : Type} [CommRing R]

/-- On two CMC branches K=S±H I, one principal component, with
R_i unchanged. Electric Weyl E=Ric+trK*K−K² differs by 2 H S. -/
theorem tidal_split (s h ric : R) :
    (ric+3*h*(s+h)-(s+h)^2)-
    (ric-3*h*(s-h)-(s-h)^2)=2*h*s := by grind

/-- Dot K = −Ric −tau*K + Λ I in Gaussian normal time. The
anisotropic part of K²−dot K changes by 5 ΔH S. -/
theorem acceleration_split (s h r lam : R) :
    ((s+h)^2-(-r-3*h*(s+h)+lam))-
    ((s-h)^2-(-r+3*h*(s-h)+lam))=10*h*s := by grind

/-- Two corrections are required: unit covector projection (−2ΔH)
and change of optical frequency (−ΔH). Keeping only the first
acceleration gives an incorrect numerical tidal coefficient. -/
theorem normalized_time_jet (delta shear : R) :
    5*delta*shear-2*delta*shear-delta*shear=2*delta*shear := by grind

/-- Sphere-moment tensor contraction and pure-trace blindness
for an arbitrary real symmetric tidal difference in its eigenframe. -/
theorem tidal_angular_sum (a b c : R) (h : a+b+c=0) :
    (a-b)^2+(b-c)^2+(c-a)^2=3*(a^2+b^2+c^2) := by grind
theorem kasner_tidal_coefficient :
    ((4:Int)^2+(-2)^2+(-2)^2=24) ∧ ((24:Int)*10=80*3) := by decide

end LQG.Kinematics.KS.HadamardCMCTide
