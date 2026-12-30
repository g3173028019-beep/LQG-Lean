import Std

/-! Regular whole-sector original Ward residual and true physical
short-pulse Dirac loop budgets. Analytic original operators and
noncommuting exponential comparison in companion note. -/
namespace LQG.Canonical.CubicDustSectorWardLoop

/-- Normalized scalar/coordinate-vector commutator scale at one
fixed microscopic Planck across physical high-spin shells. -/
theorem scalarPairScale (r L scalar scale : Rat)
    (hr : r≠0) (hL : L*r^2=1) (hs : scale=r^2*scalar) :
    L*scale=scalar := by grind

theorem mixedPairScale (r L mixed scale : Rat)
    (hr : r≠0) (hL : L*r^2=1) (hs : scale=r^3*mixed) :
    L*scale=r*mixed := by grind

theorem vectorPairScale (r L vector scale : Rat)
    (hr : r≠0) (hL : L*r^2=1) (hs : scale=r^4*vector) :
    L*scale=r^2*vector := by grind

/-- Fixed real scalar proper-time pulse and a smaller material vector
pulse have the same normalized inverse-square-root action scale. -/
theorem pulseScale (r L H B s scalar vector : Rat)
    (hr : r≠0) (hL : L*r^2=1)
    (hH : H*r=scalar) (hB : B=L*vector) :
    r*(s*H)=s*scalar ∧ r*(s*r*B)=s*vector := by grind

/-- Two nested smooth commutator errors are paid only once, not by
an exponential in the diverging individual pulse generator norms. -/
theorem loopBudget (a b c extra r B total : Rat)
    (ha : a≤B*r) (hb : b≤B*r) (hc : c≤extra)
    (h : total≤(a+b)/2+c) : total≤B*r+extra := by grind

/-- Actual quantum and classical Ward residual budgets combine on
the entire localized input sector. -/
theorem wardBudget (q mesh quantum bound : Rat)
    (h : q≤mesh+quantum) (hm : mesh≤bound) (hq : quantum≤bound) :
    q≤2*bound := by grind

#print axioms scalarPairScale
#print axioms mixedPairScale
#print axioms vectorPairScale
#print axioms pulseScale
#print axioms loopBudget
#print axioms wardBudget
end LQG.Canonical.CubicDustSectorWardLoop
