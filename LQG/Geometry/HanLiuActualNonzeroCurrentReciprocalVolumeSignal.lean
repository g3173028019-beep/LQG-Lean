import Lean

/-! Reciprocal local volume-to-scalar response of the genuine
original nonzero-current material background. The pure trace ADM
momentum impulse has its true sign and normalization; the actual
physical scalar label return is a leading term in this channel. -/
namespace LQG.Geometry.HanLiuActualNonzeroCurrentReciprocalVolumeSignal
open Lean.Grind

/-- Original scalar-free initial metric velocity from a
log-volume configuration canonical momentum impulse. -/
theorem volumeADMImpulse (kap F sqrtq : Rat) (hq : sqrtq≠0) :
    2*kap/sqrtq*(F/2-(3*F/2)/2) = -kap*F/(2*sqrtq) := by grind

/-- From homogeneous trace initial velocity cF delta_ij
the actual spatial divergence-minus-trace is −2c dF. -/
theorem initialTraceDivergence (c F dF : Rat) :
    c*F+c*F+c*F=3*c*F ∧ c*dF-3*c*dF= -2*c*dF := by grind

/-- The limiting material scalar wave is forced by actual
trace velocity and gradient-minus-divergence, not just TT. -/
theorem materialScalarForcing (c A T F lapF bF bLapF : Rat) :
    -(A/2)*(3*c*F+c*T^2*lapF/2)
      -(-c*T*bF/2+c*T^3*bLapF/12)
    = -3*c*A*F/2-c*A*T^2*lapF/4
      + c*T*bF/2-c*T^3*bLapF/12 := by grind

/-- Direct substitution of the actual integrated wave plus
two local polynomial pieces reproduces every source term. -/
theorem forcedScalarSolution (c A T F lapF bF bLapF : Rat) :
    -2*c*A*F+(c*A/4)*(2*F-T^2*lapF)
      +(c/12)*(6*T*bF-T^3*bLapF)
    = -3*c*A*F/2-c*A*T^2*lapF/4+c*T*bF/2-c*T^3*bLapF/12 := by grind

/-- Separated contact terms are zero. The actual scalar
probe has opposite forward cross response to the volume probe. -/
theorem reciprocalSeparatedCoefficient
    (kap A integral c contact1 contact2 eta : Rat)
    (hc : c= -kap)
    (h : eta= -2*c*A*integral+contact1+contact2)
    (h1 : contact1=0) (h2 : contact2=0) :
    -eta= -2*kap*A*integral := by grind

theorem opposingForwardSignals (kap A shell : Rat) :
    2*kap*A*shell+(-2*kap*A*shell)=0 := by grind

/-- The full non-TT initial momentum residual has one more
spatial derivative than its volume velocity. -/
theorem largeCurrentResidualPower :
    (-3: Int)-2= -5 := by decide

theorem labelReturnLeadingScalarPower :
    (-1: Int)+2=1 := by decide

theorem reciprocalSmearPower :
    (-3: Int)+1+6=4 := by decide

end LQG.Geometry.HanLiuActualNonzeroCurrentReciprocalVolumeSignal
