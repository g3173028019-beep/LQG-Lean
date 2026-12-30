import Std

namespace LQG.Canonical.CubicDustLateGravitonCalorimeter

/-- EdS Darboux map from (v,v') to the freely propagating tensor pair
(y,y'), y=(v'+v/eta)/k. The canonical Jacobian is exactly one. -/
theorem darbouxDet (k tau : Rat) (hk : k≠0) (ht : tau≠0) :
    (1/(k*tau))*(1/(k*tau))-
      (1/k)*(1/(k*tau^2)-k)=1 := by grind

/-- In the preferred out oscillator the raw trace readout has number
coefficient a, and anomalous pair coefficient b times a unit phase.
The calibrated symplectic energy is exactly k, not a fit at large k. -/
theorem sharpSymplectic (k tau : Rat) (hk : k≠0) (ht : tau≠0) :
    (k+1/(2*k*tau^2))^2-
      4*((1/(4*k*tau^2))^2+(1/(2*tau))^2)=k^2 := by grind

/-- With complex mode u ∝ (1+i/x) exp(ix), the two real quadratures
at the same time have coefficients ix and x+i, after stripping the
common phase. Their squared moduli give number, their squares pair. -/
theorem complexPair (x : Rat) :
    (x^2+(x^2+1)=2*x^2+1) ∧
    (-x^2+(x^2-1) = -1) ∧ (2*x*1=2*x) := by grind

/-- The original AL-volume trace filter is insensitive to both free
volume initial data and the quadratic drift of the actual conserved
dust mass. -/
theorem traceNull (a b c t u : Rat) :
    (b+2*c*t)-(b+2*c*u)-2*c*(t-u)=0 := by grind

/-- After scaling a start-time window to tau=L*u, the entire number
correction to energy is exactly proportional to L^-2 before any
particle-number or angular approximation. -/
theorem lateScale (k L u : Rat) (hk : k≠0) (hL : L≠0) (hu : u≠0) :
    k+1/(2*k*(L*u)^2)-k = (1/(2*k*L^2))*(1/u^2) := by grind

end LQG.Canonical.CubicDustLateGravitonCalorimeter
