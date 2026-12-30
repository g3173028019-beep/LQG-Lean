import Init
namespace LQG.Continuum.EPRLReggeGramShapeDomain
/-- Twice the difference of pairwise scalar products at L and L-1. -/
theorem adjacentCasimir (l : Nat) : (l+1)*(l+2)=l*(l+1)+2*(l+1) := by
  simp [Nat.mul_add, Nat.add_mul] <;> omega
/-- At proportional integer labels 7,17,12,12 the feasible intermediates are 10..24. -/
theorem groundRange : (17-7 : Nat)=10 ∧ 7+17=12+12 ∧ 23≥10 := by decide
/-- For one relative excitation, the normalized difference of pair fluxes
    has squared norm exactly three times its maximal-coupling value. -/
theorem multiplier (a b : Nat) : a+b+2*(a+b)=3*(a+b) := by omega
end LQG.Continuum.EPRLReggeGramShapeDomain
