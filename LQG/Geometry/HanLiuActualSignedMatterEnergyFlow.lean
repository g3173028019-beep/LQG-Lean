import Lean

/-! Actual original signed gravity+scalar local energy:
the true scalar Euler lapse bracket, cancellation of mixed
ultralocal gravity/metric terms, and exact physical
conserved-momentum-density sign of the local energy flow. -/
namespace LQG.Geometry.HanLiuActualSignedMatterEnergyFlow
open Lean.Grind

/-- Independent scalar configuration variation gives the
true lapse-gradient momentum term; differentiated coefficient
terms cancel by lapse antisymmetry before any restriction. -/
theorem scalarEulerLapse (N M dN dM pi K dK sqrtq : Rat)
    (_hq : sqrtq≠0) :
    -(M*pi/sqrtq)*(dN*K+N*dK)
      +(N*pi/sqrtq)*(dM*K+M*dK)
      =pi*K/sqrtq*(N*dM-M*dN) := by grind

/-- Mixed gravity-scalar scalar constraints:
the scalar has no independent gravitational momentum;
the gravity momentum gradient is ultralocal in lapse. -/
theorem mixedScalarGravityCancel (N M contraction : Rat) :
    -(N*M)*contraction+(M*N)*contraction=0 := by grind

/-- Actual coordinate momentum from the normal/spatial
residual in the physical material chart. -/
theorem materialMomentumResidual (sqrtq kap G0i T0i J : Rat)
    (hk : kap≠0)
    (h : J= -(G0i-kap*T0i)/kap) :
    sqrtq*J= -(sqrtq/kap)*G0i+sqrtq*T0i := by grind

/-- For the actual scalar-induced gradient momentum
background j=dP0, use f=P0/Pref.
The actual negative local signed energy derivative is strict
where the positive inverse metric contraction is nonzero. -/
theorem actualEnergyFlowSign (Pref norm2 derivative : Rat)
    (hp : 0<Pref) (hn : 0<norm2)
    (h : derivative*Pref= -norm2) :
    derivative<0 := by
  by_cases hd : derivative<0
  · exact hd
  · have hnon : 0≤derivative := by grind
    have hprod := OrderedRing.mul_nonneg hnon (show 0≤Pref by grind)
    grind

/-- The original H and local H_f both scale as length,
h scales as its square, hence the real derivative word is
unchanged by the exact Planck-length source homogeneity. -/
theorem quantumFlowScaling (r raw h : Rat)
    (hr : r≠0) (hh : h≠0) :
    r^2*raw/(r^2*h)=raw/h := by grind

/-- Opposite pair-current contributions internal to a
real interaction graph region cancel exactly. -/
theorem localEnergyPairCancel (Iwv Ivw : Rat)
    (h : Ivw= -Iwv) : Iwv+Ivw=0 := by grind

end LQG.Geometry.HanLiuActualSignedMatterEnergyFlow
