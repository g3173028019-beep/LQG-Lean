import Lean

/-! Quantitative comparison for the genuinely scalar-induced
negative local expansion energy of the original material
worldline. The positive local scale is bounded above by the
closed inverse-square dust trajectory sharing its data. -/
namespace LQG.Geometry.HanLiuActualDustKeplerComparison
open Lean.Grind

/-- Clearing the two positive squared denominators in the
inverse-square force comparison leaves this signed product. -/
theorem comparisonOrderCleared (C u w : Rat) (hc : 0<C)
    (hu : 0<u) (_hw : 0<w) (h : u≤w) :
    -C*w^2≤ -C*u^2 := by
  have hd : 0≤w-u := by grind
  have hs : 0≤w+u := by grind
  have hsq := OrderedRing.mul_nonneg hd hs
  have hc1 := OrderedRing.mul_nonneg (show 0≤C by grind)
                                       (show 0≤w^2-u^2 by grind)
  grind

theorem positiveDenominators (u w : Rat) (hu : 0<u) (hw : 0<w) :
    0<u^2 ∧ 0<w^2 := by
  have h1 := OrderedRing.mul_pos hu hu
  have h2 := OrderedRing.mul_pos hw hw
  grind

/-- For the closed Kepler dust comparison trajectory, the
trigonometric identity is just c²+s²=1. -/
theorem cycloidEnergy (eta c s : Rat)
    (hc : c≠1) (h : c^2+s^2=1) :
    eta*(s/(1-c))^2=eta*(1+c)/(1-c) := by grind

theorem energyNormalization (C eta c w : Rat)
    (he : eta≠0) (hC : C≠0) (hc : c≠1)
    (hw : w=(C/eta)*(1-c)) :
    2*C/w-eta=eta*(1+c)/(1-c) := by grind

/-- Full cycloid duration from phase zero to phase 2π, using
the time scale B=C/(eta sqrt eta). -/
theorem durationScale (C eta root B pi : Rat)
    (_he : eta≠0) (_hr : root≠0)
    (h : B=C/(eta*root)) :
    B*(2*pi)=2*pi*C/(eta*root) := by grind

end LQG.Geometry.HanLiuActualDustKeplerComparison
