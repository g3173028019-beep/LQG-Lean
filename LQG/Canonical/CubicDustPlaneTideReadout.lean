import Std

/-! Direct orthonormal four-curvature readout for the off-center matter
solutions. Keep the potentially nonzero time-radial cross before doing
the Lorentzian trace: Gaussian momentum need not vanish at finite time. -/
namespace LQG.Canonical.CubicDustPlaneTideReadout

/-- x=C0101, y=C0202=C0303, z=C1212=C1313, k=C2323.
The mixed entries C0212=C0313=t would have a negative contribution
to the contraction, so dropping them before trace-freeness is unsafe. -/
theorem fullWeyl (x y z k t : Rat) (r00 : x+2*y=0)
    (r11 : -x+2*z=0) (r22 : -y+z+k=0) (r01 : 2*t=0) :
    x= -k ∧ y=k/2 ∧ z= -k/2 ∧ t=0 ∧
    4*(x^2+2*y^2+2*z^2+k^2)-16*t^2=12*k^2 := by
  constructor <;> grind

/-- Ricci from zero rest-frame spatial stress with nonzero normal
momentum. The two mixed index orders each have one raised time sign. -/
theorem normalRicci (E j g : Rat) :
    4*(g*E/2)^2-2*(g*j)^2=(g*E)^2-2*g^2*j^2 := by grind

/-- Full scalar in the late normalized solution versus exact flat
FLRW; both use the four-dimensional trace subtraction. -/
theorem curvatureReadout (r : Rat) :
    r^2/3+2*r^2-r^2/3=2*r^2 ∧
    0+2*r^2-r^2/3=(5/3)*r^2 := by constructor <;> grind

#print axioms fullWeyl
#print axioms normalRicci
#print axioms curvatureReadout
end LQG.Canonical.CubicDustPlaneTideReadout
