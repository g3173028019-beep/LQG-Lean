import Std

namespace LQG.Canonical.CubicDustTriaxialPinch

/-- r>0, v=sigma/r and d(tau)/ds=r. This is the exact desingularized
sigma-current. It is not obtained by a new matter or Hamiltonian operator. -/
theorem dustShearCurrent (r v hk hq : Rat) :
    (r*hk)*v + r*(-hq-v*hk) = -r*hq := by grind

/-- The complete desingularized three-axis vector field conserves the
original graph Hamiltonian. The terms involving division by a>0 have been
cleared from the two Poisson coordinates corresponding to W=a^2. -/
theorem trueEnergy (a r v ha hj hr hk hq hv : Rat) :
    ha*(r*hj) + hj*(-r*ha) + a*(hr*(r*hk) + hk*(-r*hr+v*hv)
      + hq*hv + hv*(-hq-v*hk)) = 0 := by grind

/-- At the symmetric equilibrium the two off-axis characteristic exponents
sum to `-d` in the desingularized time and multiply to d^2 times the
indicial determinant. -/
theorem normalPair (d l : Rat) :
    d*l + d*(-1-l) = -d ∧ (d*l)*(d*(-1-l)) = -d*d*l*(1+l) := by
  constructor <;> grind

/-- The squared flux contrast is unchanged if the two transverse axes are
exchanged. Equal denominators are not cancelled at the singular point. -/
theorem exchangeEven (py pz : Rat) :
    (pz-py)*(pz-py)*(py+pz)*(py+pz) =
    (py-pz)*(py-pz)*(pz+py)*(pz+py) := by grind

end LQG.Canonical.CubicDustTriaxialPinch
