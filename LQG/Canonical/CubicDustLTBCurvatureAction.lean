import Std

namespace LQG.Canonical.CubicDustLTBCurvatureAction

/-- In a radial comoving orthonormal frame put m=M/R³ and
q=R(dM/dR)/M. These are all independent orthonormal sectional curvature
magnitudes, with multiplicities 1,2,2,1. Matter is ordinary dust, so
Ric_ab Ric^ab=Scal². This recomputes Weyl², not only its FLRW zero. -/
theorem tidalContractions (q m : Rat) :
    let kretsch := 4*((q-2)^2*m*m+2*m*m+2*(q-1)^2*m*m+4*m*m)
    let scal := 2*q*m
    kretsch-2*scal^2+scal^2/3=48*m*m*(1-q/3)^2 := by
  dsimp
  grind

/-- Multiplication by the true radial proper-volume factor yields an
ordinary radial divergence. This is the cancellation behind the sharp
spacetime mass-independent curvature cost of trapping. -/
theorem radialDivergence (q : Rat) :
    48*(1-q/3)^2-(4/3 : Rat)*(2*q)^2 = (-16)*(2*q-3) := by grind

/-- Physical inward speed v=sqrt(2M/R) obeys d(v³)/dt=6M²/R³.
All signs and powers survive clearing positive factors of R. -/
theorem compactnessRate (M R v dotCube : Rat) (speed : v*v*R=2*M)
    (chain : 2*R*dotCube=3*v*v*v*v) :
    dotCube*R*R*R=6*M*M := by grind

/-- The integrated proper Ricci action equals boundary compactness
change plus a nonnegative electric-Weyl contribution in parabolic
spherical dust. A trapped endpoint requires the strict indicated cost. -/
theorem incomingAction (ricci weyl c₀ ct pi : Rat)
    (p : 0<pi) (w : 0≤weyl) (trapped : 1<ct)
    (balance : ricci-(3/4 : Rat)*weyl=8*pi*(ct-c₀)) :
    8*pi*(1-c₀)<ricci := by
  have h := Rat.mul_pos p (show 0<ct-1 by grind)
  grind

/-- The four scalar curvature actions in the compensated domain have
exactly one independent excess, even though the conformally flat core
and the surrounding nonzero Weyl annulus have different supports. -/
theorem curvatureExcess (R W K E : Rat)
    (electric : 3*W=4*R) (riemann : K=W+5*R/3)
    (euler : E=W-4*R/3) : K=3*R ∧ E=0 := by grind

end LQG.Canonical.CubicDustLTBCurvatureAction
