import Init.Grind
/-! Algebraic calibrations for the aperture stress test of a true vacuum
plane-wave spin/field readout. Continuum propagator bounds are analytic. -/
namespace LQG.Continuum.ReggeScalarApertureControl
def omega (x p y q : Rat) := x*q-p*y
theorem interaction_phase (s a b : Rat) :
    omega s 0 ((1+a)*s) (b*s) = b*s^2 := by
  unfold omega
  grind
/-- The free subtraction shear at the output changes position, not the
momentum kick tested by a launch with zero transverse momentum. -/
theorem free_undo (s t x p : Rat) :
    omega s 0 (x-t*p) p = omega s 0 x p := by
  unfold omega
  grind
theorem rare_overlap (u : Rat) :
    1-((1-u)-u)^2=4*u*(1-u) := by grind
theorem split_optimization (e M c s : Rat) (h : e*M=1) :
    2*s+c*(e*M)*s=(2+c)*s := by rw [h]; grind
theorem phase_scaling (r2 e k : Rat) (h : r2*e=2*k) :
    r2*e/2=k := by grind
#print axioms interaction_phase
#print axioms free_undo
#print axioms rare_overlap
end LQG.Continuum.ReggeScalarApertureControl
