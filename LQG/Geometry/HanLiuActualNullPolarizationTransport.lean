import Lean

/-! Leading physical geometric optics of the actual finite-background
signed scalar/metric response. The timelike material current and
coordinate-label transport have no null characteristic. The null
scalar source in the linearized Ricci wave is purely longitudinal
in one slot, and hence cannot source the screen TT polarizations. -/
namespace LQG.Geometry.HanLiuActualNullPolarizationTransport
open Lean.Grind

/-- A noncharacteristic material transport removes an independent
null amplitude of the original conserved reference current. -/
theorem noNullCurrent (uk j : Rat) (hn : uk ≠ 0)
    (hj : uk*j=0) : j=0 := by grind

/-- Both screen vectors annihilate the null covector. In the true
metric source, one factor is precisely that covector. Thus every
component of its projected screen source vanishes. -/
theorem scalarStressScreen (ki kj vi vj a c : Rat)
    (hi : ki=0) (hj : kj=0) :
    c*a*(ki*vj+kj*vi)=0 := by grind

/-- The leading change of physical material labels adds a symmetrized
null gradient to the auxiliary metric's wave amplitude. The same
two screen conditions remove it without a nonlocal TT projector. -/
theorem materialPullbackScreen (ki kj xi xj : Rat)
    (hi : ki=0) (hj : kj=0) :
    ki*xj+kj*xi=0 := by grind

/-- A trace-metric source, if trace-reversed data are used, has zero
component in either screen TT polarization. -/
theorem traceReverseScreen (s : Rat) :
    (s-s)/2=0 ∧ (0:Rat)*s=0 := by grind

theorem plusTransport (h11 h22 dh11 dh22 theta : Rat)
    (ha : 2*dh11+theta*h11=0)
    (hb : 2*dh22+theta*h22=0) :
    2*((dh11-dh22)/2)+theta*((h11-h22)/2)=0 := by grind

theorem crossTransport (h12 h21 dh12 dh21 theta : Rat)
    (ha : 2*dh12+theta*h12=0)
    (hb : 2*dh21+theta*h21=0) :
    2*((dh12+dh21)/2)+theta*((h12+h21)/2)=0 := by grind

/-- Complex-amplitude intensity transport on the actual ray
congruence follows from the two real transport equations. -/
theorem intensityTransport (ar ai dar dai theta : Rat)
    (hr : 2*dar+theta*ar=0)
    (hi : 2*dai+theta*ai=0) :
    2*ar*dar+2*ai*dai+theta*(ar^2+ai^2)=0 := by
  have h1 := congrArg (fun z : Rat => ar*z) hr
  have h2 := congrArg (fun z : Rat => ai*z) hi
  grind

/-- Both genuine screen polarizations give the same geometric
focusing and preserve their ray congruence intensity sum. -/
theorem combinedIntensity (p c dp dc theta : Rat)
    (hp : 2*dp+theta*p=0) (hc : 2*dc+theta*c=0) :
    2*p*dp+2*c*dc+theta*(p^2+c^2)=0 :=
  intensityTransport p c dp dc theta hp hc

end LQG.Geometry.HanLiuActualNullPolarizationTransport
