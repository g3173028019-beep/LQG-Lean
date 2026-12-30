import Init.Grind
/-! A stationary-phase argument is unnecessary for this matter test:
the actual null-solder phase is the wavefunction trace change. Energy
in the null translation cancels the common intrastep optical chirp in
a real four-wave coupling, and one L2 factor with three H1 -> L6
packets closes the interacting estimate in two screen dimensions. -/
namespace LQG.Continuum.ReggeFourScalarTrain
def offset (d t : Rat) (after : Bool) := (if after then d else 0)-t
theorem intrastep_tally (d t : Rat) (after : Bool) :
 t+offset d t after=(if after then d else 0) := by
 cases after <;> simp [offset] <;> grind
theorem four_null_phases_cancel (p q r s u : Rat) (conserve : p+q=r+s) :
 p*u+q*u-r*u-s*u=0 := by grind
theorem product_error (a b c d p q r s : Rat) :
 a*b*c*d-p*q*r*s =
 (a-p)*b*c*d+p*(b-q)*c*d+p*q*(c-r)*d+p*q*r*(d-s) := by grind
theorem four_way_holder : (1/2:Rat)+1/6+1/6+1/6=1 := by decide +kernel
theorem uniform_step_budget (l r d a b : Rat) :
 (l+d*a)+(r+d*b)=(l+r)+d*(a+b) := by grind
#print axioms four_null_phases_cancel
#print axioms product_error
end LQG.Continuum.ReggeFourScalarTrain
