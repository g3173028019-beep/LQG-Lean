import Init.Grind

/-! Finite exponent budgets for closing the last unequal-spin K4
real-Cartan integration. Geometry and original tensor/radial bounds
are proved analytically in the companion note. -/
namespace LQG.Continuum.EPRLUnequalK4Pointwise

abbrev Q := Rat
def k : Q := 999/4000

/-- Two short pairs in a bounded Cartan cluster: use a top-spin
cross direction and its actual leaf ball. -/
theorem boundedPairPairBudget (s g : Q)
 (h:0≤g) (hh:4*k-5*s≤g) :
 (98/100:Q)+s+g≥117/100 := by
 unfold k at hh
 by_cases t:s≤999/5000 <;> grind

/-- Closest pair inside a triple: use an actual top direction from
the third vertex to a leaf of that pair. -/
theorem boundedTripleBudget (a b g h : Q)
 (ha:0≤a) (hab:a≤b) (hg:0≤g) (hh:0≤h)
 (glo:k-(5/2)*b-a≤g) (hlo:k-(7/2)*a≤h) :
 (98/100:Q)+b+2*a+3*g+h≥117/100 := by
 unfold k at *
 by_cases h₁: a≤999/14000
 · by_cases h₂:b≤(2/5)*(999/4000-a) <;> grind
 · grind

/-- Proper pair(s) with long cross edges: average the true magnetic
orbit rather than requiring a top-spin tree leaf. -/
theorem onePairOrbitBudget (b g : Q)
 (hb:0≤b) (hg:0≤g) (h:k-(5/2)*b≤g) :
 1+2*b+g-1/2000≥117/100 := by
 unfold k at h
 by_cases hh:b≤999/10000 <;> grind

theorem twoPairOrbitBudget (b g : Q)
 (hb:0≤b) (hg:0≤g) (h:k-(5/2)*b≤g) :
 2*b+g≥199/1000 := by
 unfold k at h
 by_cases hh:b≤999/10000 <;> grind

theorem tripleAndSingletonBudget (b : Q) (hb:0≤b) :
 (98/100:Q)+b+k≥117/100 := by unfold k;grind

theorem exactLayerMargin :
 (12:Q)/4000000=3/1000000 ∧
 (3/1000000:Q)>1/1000000 := by decide +kernel

end LQG.Continuum.EPRLUnequalK4Pointwise
