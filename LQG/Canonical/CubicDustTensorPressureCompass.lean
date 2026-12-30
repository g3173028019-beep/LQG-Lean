import Std

namespace LQG.Canonical.CubicDustTensorPressureCompass

/-- Single real standing phase and either unit-normalized polarization.
m=a0²/(2 kappa), p=-m q_eta. Clearing the 1/48 avoids any normalization
ambiguity in the completed oscillator square. -/
theorem memoryOscillator (eta m k q p : Rat) (he : eta≠0) (hm : m≠0) :
    (-eta*p/m+3*q)^2+(eta*k*q)^2 =
      (eta/m)^2*((p-3*m*q/eta)^2+(m*k*q)^2) := by grind

/-- The momentum shift used to count the physical-memory quanta is
canonical, rather than a rescaling of the oscillator action. -/
theorem changedSymplectic (c q1 q2 p1 p2 : Rat) :
    q1*(p2-c*q2)-(p1-c*q1)*q2=q1*p2-p1*q2 := by grind

def tensor (c x y : Rat) := c*x*y
/-- For any fixed marked test vector, its projection of the recovered
positive pressure matrix is an actual sum of squares. -/
theorem singleDirectional (c nx ny nz x y z : Rat) :
    x*(tensor c nx nx*x+tensor c nx ny*y+tensor c nx nz*z)+
    y*(tensor c ny nx*x+tensor c ny ny*y+tensor c ny nz*z)+
    z*(tensor c nz nx*x+tensor c nz ny*y+tensor c nz nz*z)=
    c*(nx*x+ny*y+nz*z)^2 := by unfold tensor; grind

/-- Two nonnegative beams have rank-defect witnessed by their wedge.
This is the xy minor of the full reconstructed angular pressure. -/
theorem twoBeamMinor (a b ux uy vx vy : Rat) :
    (a*ux^2+b*vx^2)*(a*uy^2+b*vy^2)-
      (a*ux*uy+b*vx*vy)^2 = a*b*(ux*vy-uy*vx)^2 := by grind

/-- For arbitrary weights on the three mutually perpendicular marked
axes, equal weights imply zero longitudinal strain tensor, but the
trace (separately calibrated rest-mass deficit) need not vanish. -/
theorem threeEqual (c : Rat) : c-(c+c+c)/3=0 := by grind

end LQG.Canonical.CubicDustTensorPressureCompass
