import Init.Grind
/-! Finite cleared oscillator algebra in the lapse derivative of the
original plus-mode length action. No Wick or continuum limit is an axiom. -/
namespace LQG.Continuum.ReggeKasnerVacuumWork
theorem diagonal_lapse_work (a b z : Rat) (hs : z^2=a*b-b^2/4) :
    z^2+b^2/4+a*b=2*(a*b) := by grind
/-- Opposite momenta produce one pair of energy/work 2F, not two
independent Bernoulli events. -/
theorem one_pair_variance (p f : Rat) :
    p*(2*f)^2-(p*(2*f))^2=4*f^2*p*(1-p) := by grind
theorem test_rational (c v r : Rat) (h : r^2=1-c^2*v^2) :
    (2*c*v)^2 + (2*r)^2 = 4 := by grind
theorem paired_clock_witness :
    (2*(3/5:Rat)/(4/5:Rat))=3/2 ∧
    (1/2:Rat)*((8/5:Rat)^2+(12/5:Rat)^2/4+(5/3:Rat)*(12/5))=4 := by decide +kernel
#print axioms diagonal_lapse_work
#print axioms paired_clock_witness
end LQG.Continuum.ReggeKasnerVacuumWork
