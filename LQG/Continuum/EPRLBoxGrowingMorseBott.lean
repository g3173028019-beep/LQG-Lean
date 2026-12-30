import Init.Grind

/-! Explicit core, annulus and reciprocal-lattice exponent budgets
for the simultaneous growing full-dimensional geometric stationary
chart. Constants/unlocalized regions are treated separately in the
mathematical proof; this is not a bare all-spin convergence theorem. -/
namespace LQG.Continuum.EPRLBoxGrowingMorseBott

abbrev Q := Rat

/-- Shrinking the amplified normal cutoff exponent with dimension
controls the core-volume factor even in the genuine 4D box. -/
theorem coreBudget (m b : Q) (mass : b*m=1/100)
 (small : b≤1/100) :
 -1/2+3*b+b*m≤ -46/100 ∧ b+ b*m-1/2≤ -48/100 := by rw [mass]; grind

/-- Repeated normal IBP: 100m integrations on a dyadic annulus with
inner normalized radius lambda^(1/(100m)). -/
theorem annulusBudget (m b : Q) (mass : b*m=1/100) :
 b*(m-2*(100*m))= -199/100 := by
 calc
  b*(m-2*(100*m)) = -199*(b*m) := by grind
  _ = -199/100 := by rw [mass]; decide +kernel

theorem poissonBudget (d m f : Q)
 (hd:1≤d) (hm:0≤m) (hm':m≤d) (hf:0≤f) (hf':f≤d) :
 100*d-f≥99*d ∧ 100*d-m/2≥(199/2)*d := by grind

/-- Negative Hermitian real part makes positive real Gaussian
regularization harmless even for an oscillatory nondegenerate normal
Hessian. Squared norm difference has exactly these terms. -/
theorem regulatorNorm (a b c e : Q) (hb:0≤b) (hc:c≤0) (he:0≤e) :
 a≤a+e*e*b-2*e*c := by
 have h1:=Rat.mul_nonneg (Rat.mul_nonneg he he) hb
 have h2:=Rat.mul_nonneg he (show 0≤-c by grind)
 grind

theorem chartExponent (n : Nat) :
 n^4*n^24=n^28 ∧ n^28*n^32=n^60 := by grind

end LQG.Continuum.EPRLBoxGrowingMorseBott
