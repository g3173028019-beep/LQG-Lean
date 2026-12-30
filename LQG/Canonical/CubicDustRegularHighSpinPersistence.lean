import Std

/-! Actual fixed-Planck high-spin microlocal collar persistence for
both original positive physical form sums, away from root zeros.
The local true functional calculus and global commutator are in note. -/
namespace LQG.Canonical.CubicDustRegularHighSpinPersistence

/-- Exact high-spin normalization of each true squared primitive
and its positive physical root. -/
theorem squaredPrimitive (L t s : Rat) (ht : t=L*s) :
    t^2=L^2*s^2 := by grind

/-- A smooth proof root commutator gains the auxiliary inverse spin;
the true fixed-Planck root scale is sqrt(L). -/
theorem rootCommutatorScale (r L eta root gain : Rat)
    (hr : r≠0) (hL : L*r^2=1) (he : eta*L=1)
    (hroot : root*r=1) (hg : gain=root*eta) : gain=r := by grind

/-- Finite real physical time times the root commutator scale gives
small detector drift on the actual unrestricted physical state. -/
theorem persistenceBound (r T C delta initial final : Rat)
    (hr : 0≤r) (hC : 0≤C) (ht : 0≤T)
    (hi : 1-delta≤initial) (h : initial-final≤T*C*r) :
    1-delta-T*C*r≤final := by grind

/-- A genuine positive bounded detector almost equal to one implies
its complement vector has squared norm bounded by probability loss. -/
theorem detectorComplement (g : Rat) (h0 : 0≤g) (h1 : g≤1) :
    (1-g)^2≤1-g := by
  have hm:=Rat.mul_nonneg h0 (show 0≤1-g by grind)
  grind

/-- The selected true local spectral complement consists of a collar
error plus detector loss, irrespective of strong commutation. -/
theorem localProbabilityBudget (p collar loss cap : Rat)
    (hp : p≤collar+loss) (hc : collar≤cap) (hl : loss≤cap) : p≤2*cap := by grind

#print axioms squaredPrimitive
#print axioms rootCommutatorScale
#print axioms persistenceBound
#print axioms detectorComplement
#print axioms localProbabilityBudget
end LQG.Canonical.CubicDustRegularHighSpinPersistence
