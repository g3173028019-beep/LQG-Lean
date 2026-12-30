import Lean

/-! The genuine optical principal amplitude on the actual material
background measures null curvature and, with the independent
scalar readout and physical time normalization, reference density.
These are local coefficient identities for the analytic optical
transport and actual Einstein source. -/
namespace LQG.Geometry.HanLiuActualNullFocusingDustReadout
open Lean.Grind

/-- On a null vector the trace part of the true Einstein source
vanishes, while the scalar and actual reference dust remain. -/
theorem originalNullRicci (kappa rho uk ph gkk trace : Rat)
    (h : gkk=0) :
    kappa*(rho*uk^2+ph^2+trace*gkk)
      =kappa*(rho*uk^2+ph^2) := by grind

/-- The initial affine ray normalization is the actual unit
material clock, U·k=-1, rather than arbitrary coordinate time. -/
theorem clockNormalizedRicci (kappa rho uk ph : Rat)
    (h : uk = -1) :
    kappa*(rho*uk^2+ph^2)=kappa*(rho+ph^2) := by grind

theorem screenShearNorm (s c : Rat) :
    s*s+c*c+c*c+(-s)*(-s)=2*(s^2+c^2) := by grind

/-- The logarithmic intensity derivative is minus expansion.
Raychaudhuri then isolates the true Ricci coefficient. -/
theorem curvatureFromIntensity (dlogI ddlogI theta dtheta sigma2 ric : Rat)
    (h1 : dlogI= -theta) (h2 : ddlogI= -dtheta)
    (hr : dtheta= -theta^2/2-sigma2-ric) :
    ric=ddlogI-dlogI^2/2-sigma2 := by grind

theorem initiallyParallelReadout
    (ddlogI theta sigma2 ric : Rat)
    (h : ddlogI=theta^2/2+sigma2+ric)
    (ht : theta=0) (hs : sigma2=0) :
    ddlogI=ric := by grind

/-- The independently known genuine scalar field derivative is
subtracted from the original total null-curvature measurement. -/
theorem genuineDustDensity
    (rho ph kappa ddlogI : Rat) (hk : kappa≠0)
    (h : ddlogI=kappa*(rho+ph^2)) :
    rho=ddlogI/kappa-ph^2 := by grind

/-- Positive reference density at the regular actual background
gives strict local log-intensity convexity of the initial pencil. -/
theorem strictFocusing (kappa rho ph z : Rat)
    (hk : 0<kappa) (hr : 0<rho)
    (hz : z=kappa*(rho+ph^2)) : 0<z := by
  have hh : 0≤ph*ph := by
    by_cases hp : 0≤ph
    · exact OrderedRing.mul_nonneg hp hp
    · have hn : 0≤ -ph := by grind
      have hnn := OrderedRing.mul_nonneg hn hn
      grind
  have hp : 0<rho+ph^2 := by grind
  have hq := OrderedRing.mul_pos hk hp
  grind

end LQG.Geometry.HanLiuActualNullFocusingDustReadout
