import Std

namespace LQG.Canonical.CubicDustOpticalRedshift

/-- Mixed divergence for K^x_y on the flat launch slice in the
K=+qdot/2 convention: e·u_y = -div K_y at nonzero e=ρW. -/
theorem physicalMomentumSign (h divK uy : Rat) (constraint : h*uy = -divK) :
    h*uy+divK=0 := by rw [constraint]; grind

structure Screen where
  xx : Rat
  xy : Rat
  yx : Rat
  yy : Rat

def read (a : Screen) (vx vy : Rat) : Rat :=
  a.xx*vx^2+(a.xy+a.yx)*vx*vy+a.yy*vy^2

/-- B_ij = nabla_i u_j on the x,y launch screen. The velocity
gradient is not symmetrized before the photon contracts it. -/
def velocityScreen (W A B eps kb : Rat) : Screen :=
  ⟨W*A,-W*eps-kb,-W*eps,W*B⟩

theorem twoRays (W A B eps kb d : Rat) (hd : 2*d^2=1) :
    read (velocityScreen W A B eps kb) d d -
    read (velocityScreen W A B eps kb) d (-d) = -2*W*eps-kb := by
  calc
    _=(-2*W*eps-kb)*(2*d^2) := by simp only [read,velocityScreen]; grind
    _=_ := by rw [hd]; grind

/-- Adding rotation to a spatial derivative matrix has no response
in the local photon-energy contraction, not even for an oblique ray. -/
theorem antisymmetricInvisible (a : Screen) (t vx vy : Rat) :
    read ⟨a.xx,a.xy+t,a.yx-t,a.yy⟩ vx vy=read a vx vy := by
  simp only [read]
  grind

/-- Product-rule cancellation for the physical matter metric
f=f_normal+k*I*Y at linear order. Time-constant material Y is
NOT silently equated to a normal-frame velocity gradient. -/
theorem normalShearRecovery (fdot k Idot Y cosP : Rat) :
    ((fdot+k*Idot*Y)*cosP-k*Y*Idot*cosP)=fdot*cosP := by grind

/-- Moving-ray integration by parts leaves only an endpoint datum,
a derivative of the background phase, and the material correction. -/
theorem movingPhase (f fdot c cdot k Y a2i : Rat) :
    (fdot-k*Y*a2i)*c=(fdot*c+f*cdot)-f*cdot-k*Y*a2i*c := by grind

/-- On an on-shell background ray, the first-order changes in the
normal geodesic direction cancel against those in metric normalization.
The matrix shear, not an arbitrary light unperturbation, remains. -/
theorem normalizedPhoton (H dnorm dK dPhoton : Rat)
    (hn : dnorm+dPhoton=0) : dK+H*dnorm+H*dPhoton=dK := by grind

/-- Angular variance of the critical sky quadrupole −r n_x n_y
from the normalized round-sky fourth mixed moment. -/
theorem skyVariance (r oddMean fourth : Rat) (hm : oddMean=0)
    (h4 : 15*fourth=1) :
    15*(r^2*fourth-(r*oddMean)^2)=r^2 := by
  rw [hm]
  calc
    _=r^2*(15*fourth) := by grind
    _=_ := by rw [h4]; grind

end LQG.Canonical.CubicDustOpticalRedshift
