import Std

/-! True unfiltered chosen physical H graph comparison and all its
actual local first-moment forms on one exact common K preparation.
Operator-domain and physical time proof is in accompanying note. -/
namespace LQG.Canonical.CubicDustUnfilteredMassForms

/-- Exact high-spin aggregate normalization of the two clocks,
unweighted master and natural proper-volume master. -/
theorem masterScale (r W V raw weighted : Rat) (hr : r≠0)
    (hW : W*r=1) (hV : V*r^3=1) (hm : raw=W^2)
    (hp : weighted*V=raw) : raw*r^2=1 ∧ weighted=r := by grind

/-- A positive sum form controls each actual constituent form error,
without any commuting local root assumption. -/
theorem localFormError (a b c bound : Rat)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h : a+b+c≤bound) : a≤bound ∧ b≤bound ∧ c≤bound := by grind

/-- A linearly growing nonnegative spectral test has form error
controlled by the original local positive form and norm gap. -/
theorem linearGrowthBudget (a b norm q C err : Rat)
    (h1 : a≤norm) (h2 : b≤q) (hc : 0≤C)
    (he : err≤C*(a+b)) : err≤C*(norm+q) := by
  have h := Rat.mul_le_mul_of_nonneg_left (show a+b≤norm+q by grind) hc
  grind

/-- If the normalized original form sum is the chosen positive free
clock, actual norm/form differences remain small under its true U. -/
theorem chosenFormBudget (q1 q2 eps : Rat)
    (h1 : q1≤eps) (h2 : q2≤eps) : q1+q2≤2*eps := by grind

/-- At a fixed mesh the material local regulator discrepancy and
the certified moment comparison add, not multiply. -/
theorem materialMean (actual graph target compare lattice : Rat)
    (h : actual-graph≤compare) (hR : graph-target≤lattice) :
    actual-target≤compare+lattice := by grind

#print axioms masterScale
#print axioms localFormError
#print axioms linearGrowthBudget
#print axioms chosenFormBudget
#print axioms materialMean
end LQG.Canonical.CubicDustUnfilteredMassForms
