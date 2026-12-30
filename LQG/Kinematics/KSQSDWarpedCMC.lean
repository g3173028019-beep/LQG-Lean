import LQG.Kinematics.KSQSDBCCRotatingShear

/-! Algebra of curved constant-mean-curvature scalar data.
q=diag(1,exp(2u),exp(-2u)), K diagonal in its orthonormal triad.
Use doubled eigenvalues to avoid any field/division hypothesis.
The real Levi-Civita/Regge transport and quantum preparation are separate arguments. -/
namespace LQG.Kinematics.KS.QSDWarpedCMC
open Lean.Grind

section
variable {F : Type} [CommRing F]
/-- Twice the three eigenvalues; the shear amplitude a is signed. -/
def A2 (h a u : F) := 2*h+2*a*u
def B2 (h a u : F) := 2*h-a*u+a
def C2 (h a u : F) := 2*h-a*u-a

theorem cmc (h a u : F) : A2 h a u + B2 h a u + C2 h a u = 6*h := by
  unfold A2 B2 C2
  grind

theorem transverse_gap (h a u : F) : B2 h a u-C2 h a u=2*a := by
  unfold B2 C2
  grind

/-- The nonzero gradient of the axial eigenvalue cancels the two
connection terms in the covariant momentum constraint. -/
theorem momentum_x (h a u du : F) :
    2*a*du+du*(C2 h a u-B2 h a u)=0 := by
  unfold B2 C2
  grind

theorem scalar_intrinsic (du ddu : F) :
   (-2*du^2)+(-ddu)+ddu = -2*du^2 := by grind

/-- u'(x)^2=k^2(eps^2-u(x)^2).  The constraint is
uniform even though scalar curvature itself is not. -/
theorem hamiltonian (h a u du k eps : F)
    (hf : du^2=k^2*(eps^2-u^2)) (ha : 3*a^2=4*k^2) :
    4*(-2*du^2)+(6*h)^2-
      ((A2 h a u)^2+(B2 h a u)^2+(C2 h a u)^2)
      = 24*h^2-2*a^2-8*k^2*eps^2 := by
  unfold A2 B2 C2
  rw [hf]
  calc
    _ = (24*h^2-2*a^2-8*k^2*eps^2)+2*(4*k^2-3*a^2)*u^2 := by grind
    _ = _ := by rw [ha]; grind

/-- The compared independent proper expansion accelerations retain
a spatial curvature term after removing the ordinary trace damping. -/
theorem differential_acceleration (ddu th b c : F) :
    (ddu-th*b)-(-ddu-th*c)+th*(b-c)=2*ddu := by grind

/-- Radial contraction of the genuine connection rate in the local
triad, where the differentiated spatial spin-connection trace vanishes. -/
theorem euler_trace (r t s g : F) :
    g*((-r-t^2)+s) = -g*(r+t^2-s) := by grind

end
end LQG.Kinematics.KS.QSDWarpedCMC
