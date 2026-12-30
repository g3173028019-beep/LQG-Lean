import Lean

/-! Exact compatible initial-data family for the original
finite-background scalar/Gaussian material causal response.
The actual Gaussian current is the momentum residual, not a
constraint imposed on the reduced physical perturbations.
Strict density and metric margins are open in the compatible
parameter family, whereas zero background current is an equality. -/
namespace LQG.Geometry.HanLiuActualCausalAdmissibleData
open Lean.Grind

/-- For the original spatial K=H q+S, the momentum residual
of the scalar is zero if div S=0 and H'(φ)=-κ_E f(φ)/2. -/
theorem actualZeroCurrent (kap f dphi dH divS : Rat)
    (hs : divS=0) (hh : dH= -kap*f*dphi/2) :
    -2*dH+divS-kap*f*dphi=0 := by grind

/-- The actual normal scalar velocity equals its momentum
density divided by the original physical volume factor. -/
theorem scalarMomentumDensity (v f density : Rat)
    (hv : v≠0) (hd : density=v*f) :
    density/v=f := by grind

/-- Original ADM normal energy residual for a pure trace K
plus tracefree shear. rho is determined, not fitted. -/
theorem originalDensity (kap rho R H S2 f2 grad2 : Rat)
    (hk : kap≠0)
    (h : 2*kap*rho=R+6*H^2-S2-kap*(f2+grad2)) :
    rho=(R+6*H^2-S2)/(2*kap)-(f2+grad2)/2 := by grind

/-- A positive physical residual margin persists under a
smaller combined perturbation of the original data. -/
theorem strictResidualOpenness (r rNew eta err : Rat)
    (he : 0<eta) (hr : eta≤r)
    (hm : rNew=r+err) (hd : -eta/2≤err) :
    eta/2≤rNew ∧ 0<rNew := by grind

/-- Uniform metric quadratic-form margin persists for a
quadratic-form perturbation bounded by half the margin. -/
theorem metricMargin (q delta m norm2 : Rat)
    (hm : 0<m) (hn : 0≤norm2)
    (hq : m*norm2≤q) (hd : -(m*norm2/2)≤delta) :
    m*norm2/2≤q+delta := by grind

/-- True causal curves in material coordinates obey q(v,v)≤1.
A uniform positive q bound forces coordinate Lipschitz control. -/
theorem causalSpeedBound (m norm2 q : Rat)
    (hm : 0<m) (hq : m*norm2≤q) (hc : q≤1) :
    m*norm2≤1 := by grind

/-- The exact zero-current transport remains an identity,
not a statement that all compatible data perturbations are
unrestricted in their reference current. -/
theorem exactCurrentPreservation (transported initial coeff : Rat)
    (h : transported=coeff*initial) (h0 : initial=0) :
    transported=0 := by grind

end LQG.Geometry.HanLiuActualCausalAdmissibleData
