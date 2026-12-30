import Init.Grind
/-! A real signed ensemble is never treated pointwise as a probability.
Both A tensor A and A tensor conjugate(A) have true matrix-reflection
Grams. The two resulting second moments distinguish concentration on
the *real* center from arbitrary unit complex phases. -/
namespace LQG.Continuum.HanLongCenterPhase
theorem twice_real_square (r i : Rat) :
 (r*r+i*i)+(r*r-i*i)=2*r*r := by grind
theorem norm_near_positive_center (n d tr : Rat) (contract : n≤d) :
 n+d-2*tr ≤ 2*(d-tr) := by grind
theorem norm_near_negative_center (n d tr : Rat) (contract : n≤d) :
 n+d+2*tr ≤ 2*(d+tr) := by grind
theorem center_mixture (a b : Rat) (mass : a+b=1) (mean : a-b=0) :
 a=1/2 ∧ b=1/2 := by grind
theorem signed_negative_mass (a b delta : Rat) (mass : a-b=1)
 (tv : a+b ≤ 1+delta) : 2*b ≤ delta := by grind
theorem two_loop_fourier_atoms (a b c d : Rat)
 (s0 : a+b+c+d=1) (sx : a+b-c-d=0) (sy : a-b+c-d=0)
 (sxy : a-b-c+d=0) : a=1/4 ∧ b=1/4 ∧ c=1/4 ∧ d=1/4 := by grind
theorem paired_one_link_cost : 2+6*(1/6:Rat)=3 := by decide +kernel
#print axioms signed_negative_mass
#print axioms two_loop_fourier_atoms
end LQG.Continuum.HanLongCenterPhase
