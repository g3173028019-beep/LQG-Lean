import Init.Grind
/-! First long-clock ratio at the exactly balanced Han fugacity.
Twice all exponents to clear halves. The root's signed spectral transfer
inequality and the analytical pressure bounds are used in the note. -/
namespace LQG.Continuum.HanBalancedPhysical
def p (slice clock : Int) := -30*slice*clock+3
theorem first_ratio_cancels_toron (s k : Int) :
    p s k-p s 2= -30*s*(k-2) := by unfold p; grind
theorem further_clock_cost (k alpha u b : Rat) (h : (k-2)*alpha=k*b-2*u) :
    (k-2)*(alpha-b)=2*(b-u) := by grind
theorem six_face_leak (n : Nat) : (n^2)^3=n^6 := by grind
theorem anchored_haar_loss (reg center : Rat) :
    2*(reg/2+center)=reg+2*center := by grind
#print axioms first_ratio_cancels_toron
#print axioms further_clock_cost
end LQG.Continuum.HanBalancedPhysical
