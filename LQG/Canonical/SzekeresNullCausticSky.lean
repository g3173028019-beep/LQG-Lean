import Std

namespace LQG.Canonical.SzekeresNullCausticSky

/-- After multiplying by R cos(chi), changing from proper time to the
material radial parameter cancels the inverse first-crossing Jacobian. -/
theorem angleChange (D Dt H R k c s : Rat) :
    R*(H*D-Dt)*c*s^2+D*s^2-R*k*c*s
    = -s*(R*c*(Dt-H*D)*s-D*s+R*k*c) := by grind

/-- After the same change the angular turning of the direction in
Cartesian coordinates contains no apparent inverse-D pole. -/
theorem totalTurn (D Dt H R k c s : Rat) :
    (D*s-R*k*c)+(R*c*(Dt-H*D)*s-D*s+R*k*c)
    = R*c*(Dt-H*D)*s := by grind

/-- Density K=4 pi rho and m=M/R^3 fix both eigenvalues, including
the Weyl cancellation in the out-of-plane polarization of a grazer. -/
def inPlane (K m u : Rat) := K-(3*m-K)*(1-u^2)
def outPlane (K m u : Rat) := K+(3*m-K)*(1-u^2)
theorem splitScreen (K m u : Rat) :
    inPlane K m u = K*(2-u^2)-3*m*(1-u^2) ∧
    outPlane K m u = K*u^2+3*m*(1-u^2) ∧
    inPlane K m u + outPlane K m u = 2*K := by
  unfold inPlane outPlane
  constructor
  · grind
  · constructor <;> grind

/-- In the regular grazing blow-up mu/tau=-1/(2R), r-r0 over
tau=1/(2aR). These signs describe the branch on its regular past. -/
theorem grazingBalance (R a u v w : Rat) (hr : R ≠ 0) (ha : a ≠ 0)
    (normal : 2*R*u = -1) (material : a*v = -u)
    (angle_ : R*w = -1) :
    2*a*R*v=1 ∧ 2*u=w := by
  constructor <;> grind

/-- D~a tau, mu~tau u; the singular Ricci contribution to the
out-of-plane channel is nevertheless O(tau), unlike the in-plane one. -/
theorem grazingScreenScaling (N a m u tau : Rat) (ha : a ≠ 0)
    (ht : tau ≠ 0) :
    2*a*tau*outPlane (N/(2*a*tau)) m (tau*u)
    = N*tau^2*u^2+6*a*tau*m*(1-tau^2*u^2) := by
  unfold outPlane
  grind

end LQG.Canonical.SzekeresNullCausticSky
