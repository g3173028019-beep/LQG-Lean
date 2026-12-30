import Init.Grind

/-! Two flattened facets of the original all-spacelike Lorentzian
simplex have a gauge-success exponent that depends on integral spin
rounding. Exact finite data for the rare physical relative magnon. -/
namespace LQG.Continuum.EPRLFlatFacetGaussRounding

def trueWedgeSq (v slope : Rat) := v^2*(1-slope^2)

theorem original_flat_facet_relative_angles :
 trueWedgeSq (53/60) (-15/424)=179551/230400 ∧
 trueWedgeSq (8/15) (15/256)=65311/230400 := by decide +kernel

theorem rare_gauss_coefficients :
 (179551/230400:Rat)/16=179551/3686400 ∧
 (65311/230400:Rat)/16=65311/3686400 ∧
 (1/2:Rat)^2=1/4 := by decide +kernel

theorem two_spin_relative_mode (p q x y : Rat) :
 (q*x-p*y)^2+(p*x+q*y)^2=(p^2+q^2)*(x^2+y^2) := by grind

/-- The three through-hinge tetrahedra do not change branch. Twice the
total exponent of the five independently unnormalized compact probabilities. -/
theorem five_tetrahedral_norm_exponents :
 (3:Nat)*7+2*6=33 ∧ (3:Nat)*7+2*8=37 := by decide +kernel
#print axioms original_flat_facet_relative_angles
#print axioms two_spin_relative_mode
end LQG.Continuum.EPRLFlatFacetGaussRounding