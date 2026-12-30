import Std

namespace LQG.Canonical.CubicDustRegularScaleAliases

/-- In the homogeneous rectangular-face calculation, after substituting
alpha=beta*H*side, a subcell factor loses all explicit scale and grid-m
dependence, retaining only the oscillating phase. Here t is sin(alpha/2m). -/
theorem fineFlux (side m alpha beta H t : Rat) (hm : m≠0) (ha : alpha≠0)
    (h : alpha=beta*H*side) :
    (side/m)^2*(t/(alpha/(2*m)))^2*(beta*H)^2=4*t^2 := by
  have hb : beta≠0 := by intro h0; simp [h0] at h; grind
  have hh : H≠0 := by intro h0; simp [h0] at h; grind
  have hs : side≠0 := by intro h0; simp [h0] at h; grind
  grind

/-- At common H, scaling alpha and proper side by the same factor
preserves L²/alpha², including nonzero-flux regular labels. -/
theorem scaleRatio (L alpha c : Rat) (ha : alpha≠0) (hc : c≠0) :
    (c*L)^2/(c*alpha)^2=L^2/alpha^2 := by grind

/-- The observable elementary plaquette and area remove the Hubble-rate
alias. This does not remove the physical-volume alias. -/
theorem intensiveInversion (P F beta H s2 : Rat)
    (plaquette : P=1-2*s2^2) (area : F*(beta*H)^2=4*s2) :
    8*(1-P)=F^2*(beta*H)^4 := by
  rw [plaquette]
  calc
    _=(4*s2)^2 := by grind
    _=(F*(beta*H)^2)^2 := by rw [area]
    _=_ := by grind

/-- A red-mass/size ambiguity cannot be blamed on differing intensive
matter densities: the common Friedmann solution scales the total rest
charge cubically. -/
theorem totalCharge (rho n L c : Rat) :
    rho*(n*(c*L))^3=c^3*(rho*(n*L)^3) := by grind

/-- Same-phase closed-winding first derivatives differ in direct
proportion to the omitted windings, for nonstationary dust. -/
theorem clockSlopeDifference (n alpha extra acceleration sinPhase : Rat) :
    -n*(alpha+extra)*acceleration*sinPhase/2 -
      (-n*alpha*acceleration*sinPhase/2)= -n*extra*acceleration*sinPhase/2 := by grind

/-- One independent physical derivative of the winding determines the
square of the true side generically, without selecting an angle branch. -/
theorem derivativeResolves (w dw n beta L acc sn : Rat)
    (circle : sn^2=1-w^2) (timeLaw : 2*dw= -n*beta*L*acc*sn) :
    4*dw^2=n^2*beta^2*L^2*acc^2*(1-w^2) := by
  calc
    _=(2*dw)^2 := by grind
    _=(-n*beta*L*acc*sn)^2 := by rw [timeLaw]
    _=n^2*beta^2*L^2*acc^2*sn^2 := by grind
    _=_ := by rw [circle]

end LQG.Canonical.CubicDustRegularScaleAliases
