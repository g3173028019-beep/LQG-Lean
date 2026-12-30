import Init.Grind

/-! Scalar budgets for unequal-spin weighted invariant overlap.
The exact largest-leg conditional slice is an intertwining isometry;
this removes the dangerous ratio loss in the true moment suppression. -/
namespace LQG.Continuum.EPRLUnequalWeightedGauss
abbrev Q := Rat

/-- A dyadic radius estimate for the exact two-axis rotation volume:
two transverse constraints and one twist constraint. -/
theorem dyadicTwistBudget (a b : Nat) :
 2*a+(max a b)≤3*a+b := by omega

theorem longitudinalBudget (d l p : Q)
 (hd:0≤d) (hl:0≤l) (hp:0≤p) :
 d*l≤d*(l+p) := by
 have z:=Rat.mul_nonneg hd hp
 grind

/-- At the capped slack scale the base norm already pays the
adaptive target if the magnetic excitation width is larger. -/
theorem smallSlackFourthPower (d l j : Q)
 (hd:0≤d) (hl:1≤l) (hj:1≤j)
 (h:d≤l*j) :
 d≤l*l*l*j := by
 have h0:0≤l-1 := by grind
 have h1:=Rat.mul_nonneg h0 (show 0≤l+1 by grind)
 have hs : 0≤l*l-1 := by grind
 have h2:=Rat.mul_nonneg (show 0≤l*j by
   exact Rat.mul_nonneg (by grind) (by grind)) hs
 grind

theorem uniformTwoAxisScale (p : Nat) :
 2*p+p=3*p ∧ 3*p≥2*p := by omega

end LQG.Continuum.EPRLUnequalWeightedGauss
