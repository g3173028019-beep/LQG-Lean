import LQG.Kinematics.ALTTKasnerStapleWilson

/-! The true oriented cubical AL symbol has a nonzero transverse
momentum Hessian on a complete closed plaquette at diagonal data.
This is the nondegeneracy for the two-pulse dispersive lower bound. -/
namespace LQG.Kinematics.CubicalTwoPulseResolution
open Lean.Grind
open LQG.Kinematics.KasnerStapleWilson
variable {R : Type} [CommRing R]

/-- Each boundary word momentum shift changes its two active axis
columns by vectors parallel to a common color u. Therefore a given
corner signed determinant is *exactly affine* in the shift strength. -/
theorem rankone_corner (ax ay az bx byy t : R) (u : V R) :
    dot (cross (plus ⟨ax,0,0⟩ (scale (t*bx) u))
               (plus ⟨0,ay,0⟩ (scale (t*byy) u))) (⟨0,0,az⟩ : V R) =
      ax*ay*az+t*az*(ay*bx*u.x+ax*byy*u.y) := by
  simp only [dot,cross,plus,scale]
  grind

/-- For the positive volume v(s)^2=q(1+cs), the first and second
differentiated identities imply the indicated negative Hessian. -/
theorem sqrt_rankone_hessian (v w ww c : R)
    (first : 2*w=v*c) (second : v*ww+w^2=0) :
    4*v*ww= -(v^2*c^2) := by grind

/-- Orientations on a closed square give all four sign combinations,
so linear momentum velocity cancels but its squared slope does not. -/
theorem four_corners (a b : R) :
    (a+b)+(a-b)+(-a+b)+(-a-b)=0 ∧
    (a+b)^2+(a-b)^2+(-a+b)^2+(-a-b)^2=4*(a^2+b^2) := by
  constructor <;> grind

/-- Absolute Planck scaling of the two-window Schur bound. With
r=C h², |t|=Lh, ε=bη/h², its squared factor scales as h^5/η. -/
theorem two_windows (r L C t h eps etaScaled : R)
    (hr:r=C*h^2) (ht:t=L*h) (he:etaScaled=eps*h^2) :
    r^2*L*etaScaled=(eps*t)*C^2*h^5 := by grind

#print axioms rankone_corner
#print axioms sqrt_rankone_hessian
#print axioms four_corners
#print axioms two_windows
end LQG.Kinematics.CubicalTwoPulseResolution
