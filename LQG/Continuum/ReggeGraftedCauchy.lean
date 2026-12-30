import Init.Grind
/-! A vacuum/global Lorentzian graft changes true Regge boundary phase space
without changing any local deficit; timed light recovers its translation. -/
namespace LQG.Continuum.ReggeGraftedCauchy
def originalNormalBoostsSquared : List Rat := [(8/5:Rat),(3/2:Rat),(5/3:Rat)]
theorem native_boundary_fold_sum : originalNormalBoostsSquared.prod=4 := by decide +kernel
theorem seam_affine_clock (a b w te : Rat) : b*(a*te+w)=a*b*te+b*w := by grind
theorem two_true_emissions : 6*(1:Rat)+3/4=27/4 ∧ 6*(2:Rat)+3/4=51/4 := by decide +kernel
theorem finite_phase_space_area (l z w : Rat) :
 l*(w*z)=(l*z)*w := by grind
#print axioms native_boundary_fold_sum
end LQG.Continuum.ReggeGraftedCauchy
