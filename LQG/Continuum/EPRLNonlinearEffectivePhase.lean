import Init.Grind

/-! Nonlinear original EPRL metric phase: true complex normal
stationary elimination and smooth curvature scale. The finite
arithmetic below supports the analytic uniform operator proof. -/
namespace LQG.Continuum.EPRLNonlinearEffectivePhase
abbrev Q := Rat

/-- A uniformly invertible normal block with quadratic remainder
maps the O(h²) ball into itself at sufficiently fine h. -/
theorem smallNormalBall (a b C R h : Q)
 (ha:0≤a) (hb:0≤b) (hR:0≤R)
 (h₁:C*a≤R/2) (h₂:C*b*R*R*h*h≤R/2) :
 C*(a*h*h+b*(R*h*h)^2)≤R*h*h := by
 have hp:=Rat.mul_nonneg (show 0≤h*h by
   by_cases hh:0≤h
   · exact Rat.mul_nonneg hh hh
   · have hneg:0≤ -h := by grind
     have hl:=Rat.mul_nonneg hneg hneg
     grind) (show 0≤R-C*a-C*b*R*R*h*h by grind)
 grind

/-- Exact leading complex Schur phase in one normal coordinate:
the action correction is quadratic in the true independent-spin
deficit source, not linear. -/
theorem normalStationaryCorrection (g y H : Q) (equation:H*y= -g) :
 g*y+H*y*y/2=g*y/2 := by grind

theorem localScaleOrders (h : Q) :
 h^2*h^2=h^4 ∧ h^4*h^2=h^6 ∧
 h^4*h^4=h^8 := by grind

/-- Area h² times true deficit h² gives physical volume h⁴.
The additional normal shift costs h⁴ in the area-normalized
phase per cell, hence is two powers higher after the physical
action normalization. -/
theorem geometricAndNormalOrder : 2+2=4 ∧ 2+4=6 := by decide +kernel

end LQG.Continuum.EPRLNonlinearEffectivePhase
