import Std

namespace LQG.Canonical.CubicDustPinchGaussLift

/-- The triple of centered fluxes has one macroscopic and two collapsing
norms. The spin-frame components below are the already normalized ones. -/
def det3 (a b c d e f g h i : Rat) : Rat :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem anisotropicTriple (w r a b c d e f g h i : Rat) :
    det3 (w*a) (w*b) (w*c) (r*d) (r*e) (r*f) (r*g) (r*h) (r*i) =
    w*r*r*det3 a b c d e f g h i := by dsimp [det3]; grind

/-- Squared Lipschitz comparison to the positive unit classical determinant
for either spectral orientation of the AL triple. Exact positive-branch
factorization; it does not presume the wave packet has no negative tail. -/
theorem positiveRootFactor (v : Rat) :
    (v*v-1)*(v*v-1)-(v-1)*(v-1)=(v-1)*(v-1)*v*(v+2) := by grind

theorem negativeRootFactor (v : Rat) :
    (-v*v-1)*(-v*v-1)-(v-1)*(v-1)=v*v*v*v+v*v+2*v := by grind

/-- On one smooth gauge frame the packet has the local score contribution
eta/sigma and geometric orientation contribution n*sigma. Their balancing
condition is n*sigma^2=eta. -/
theorem balance (n sig eta err : Rat) (s : n*sig*sig=eta)
    (r : sig*err=n*sig*sig+eta) : sig*err=2*eta := by grind

end LQG.Canonical.CubicDustPinchGaussLift
