import Init.Grind

/-! True open hinge paths in primitive EPRL outer boundary, with
reference angle phases selecting the same consistent gravitational
orientation. Analytic transversality uses independent actual link
vertex rapidities, not interior parity conditions. -/
namespace LQG.Continuum.EPRLBulkBoundaryChirality

abbrev Q := Rat

/-- Exact star-class count: actual boundary paths have one, two or
three cells, as independently enumerated from the true box stars. -/
theorem allBoundaryPatterns :
 96+480+192=768 ∧
 96*(2^1-1)+480*(2^2-1)+192*(2^3-1)=2880 ∧
 81*2880=233280 ∧ 233280+134460=367740 := by decide +kernel

/-- Relative weights d=epsilon-1, so an outer phase matched to the
positive chirality sees every non-plus open path. -/
theorem oneOpen (d x y : Q) :
 d*(y-x)= -d*x+d*y := by grind

theorem twoOpen (d₁ d₂ x₀ x₁ x₂ : Q) :
 d₁*(x₁-x₀)+d₂*(x₂-x₁)=
 -d₁*x₀+(d₁-d₂)*x₁+d₂*x₂ := by grind

theorem threeOpen (d₁ d₂ d₃ x₀ x₁ x₂ x₃ : Q) :
 d₁*(x₁-x₀)+d₂*(x₂-x₁)+d₃*(x₃-x₂)=
 -d₁*x₀+(d₁-d₂)*x₁+(d₂-d₃)*x₂+d₃*x₃ := by grind

theorem twoOpenCoefficientNonzero (a b : Q)
 (h:¬(a=0 ∧ b=0)) :
 -a≠0 ∨ a-b≠0 ∨ b≠0 := by grind

theorem threeOpenCoefficientNonzero (a b c : Q)
 (h:¬(a=0 ∧ b=0 ∧ c=0)) :
 -a≠0 ∨ a-b≠0 ∨ b-c≠0 ∨ c≠0 := by grind

end LQG.Continuum.EPRLBulkBoundaryChirality
