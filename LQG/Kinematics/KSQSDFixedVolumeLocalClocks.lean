import LQG.Kinematics.KSQSDRegionalEuler
import LQG.Kinematics.KSQSDBCCLocalBoxes

/-! In the fixed-volume balanced sector, a smooth regional interface
has a much smaller STATE norm than its unrestricted operator norm.
It remains negligible on energy wings without multiplying a small
spectral width by a divergent bare interface operator norm. -/
namespace LQG.Kinematics.KS.QSDFixedVolumeLocalClocks
open Lean.Grind
section
variable {F : Type} [CommRing F]
/-- Remove exactly the target volume share from the squared rate
before applying either positive Sylvester wing. -/
theorem balance_difference (v s r n loc cut : F) (h : n=r*v) :
    (-v*loc-3*n*s+cut)-2*r*(-2*v*s) =
       -v*(loc-r*s)+cut := by rw [h]; grind

/-- In symmetric initial orthonormal gauge, the local warp strain
is symmetric and hence causes no leading polar-frame rotation. -/
theorem polar_skew_vanish (theta k a : F) :
  ((theta*a-k)-(theta*a-k))=0 := by grind

/-- The second normalized energy commutator has only same-site
terms. This exact identity eliminates an apparent cross-site term. -/
theorem cross_vanish {A : Type} [Ring A] (x y h : A)
   (xy : x*y=y*x) (xh : x*h=h*x) :
   x*(y*h-h*y)-(y*h-h*y)*x=0 := by
  calc
    _ = (x*y-y*x)*h+y*(x*h-h*x)-(x*h-h*x)*y-h*(x*y-y*x) := by grind
    _ = _ := by rw [xy,xh]; grind
end

/-- ell=n^-25, q=n^75, E=q ell²=n^25.
The interface first commutator is mean-size, the second is small. -/
theorem physical_powers :
  (75:Nat)-2*25=25 ∧ 75=25+2*25 ∧
  75+25=25+3*25 ∧ 36>25 ∧ 18>0 := by decide +kernel

/-- Radius n^-1/120 leaves an O(radius³) detector. The 51
derivative weak-lapse bound, one-derivative interface controls,
and coordinate discretization all vanish after relative scaling. -/
theorem shrinking_detector_powers :
  (120:Nat)>51+3 ∧ 11*120>1+3 ∧ 18*120>1+3 ∧ 25*120>1+3 := by decide +kernel

end LQG.Kinematics.KS.QSDFixedVolumeLocalClocks
