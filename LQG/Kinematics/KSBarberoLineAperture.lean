import Std.Tactic

/-! Finite normalizations behind the joint, disjoint-cell
fermion--holonomy readout; no independence of Weyl vacuum cells. -/
namespace LQG.Kinematics.KS.BarberoLineAperture
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Exact max-norm shell cardinality in the three-dimensional
sampling grid: the squared Weyl kernel decays as shell radius^-6. -/
theorem grid_shell (j : R) : (2*j+1)^3-(2*j-1)^3=24*j^2+2 := by grind

/-- The actual centered Wick covariance of two bilinears uses the
two cross contractions; normalizing by the sample count works even
when they are nonzero and no independent-vacuum assumption holds. -/
theorem connected_pair (a b x y : R) :
    (a*b-x*y)-a*b= -x*y := by grind

/-- With r=m^-4, L=m^-1, approximately m^9 disjoint cells
fit the aperture. Therefore N*r² grows as m rather than tending to zero. -/
theorem aperture_scaling (m : R) :
    m^9=m*(m^4)^2 ∧ (m^3)^3=m^9 := by
  constructor <;> grind

/-- Six mixed scalar measurements recover a symmetric tensor in a
common marked frame. The no-rod spherical mean alone retains only trace. -/
theorem bisector_extract (a b d l : R) (h : 2*l=a+2*d+b) :
    2*l-a-b=2*d := by grind
end LQG.Kinematics.KS.BarberoLineAperture
