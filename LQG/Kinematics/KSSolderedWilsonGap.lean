import Std.Tactic

/-! Positive soldered-triad / spin-link gap criterion and locality
for a nearest-neighbor gravitational Wilson kernel. -/
namespace LQG.Kinematics.KS.SolderedWilsonGap
open Lean.Grind
variable {R : Type} [CommRing R]

/-- s=|cos θ|, edge-distance^2=2−2s, while the observed spin-one
frame discrepancy is 4(1−cos²θ). The center sign stays unobserved. -/
theorem spin_lift_vs_adjoint (s : R) :
  4*(2-2*s)-(2-2*s)^2=4*(1-s^2) := by grind

theorem triad_trace (c u : R) (h : c^2+u^2=1) :
  3-(1+2*(c^2-u^2))=4*u^2 := by grind

/-- A local vertex change by center signs cannot change the
plaquette sign. Hence the three noncontractible seam signs cannot
be removed by invoking merely contractible plaquettes. -/
theorem center_plaquette (a b c d h k l m : R)
    (ha : a^2=1) (hb : b^2=1) (hc : c^2=1) (hd : d^2=1) :
    (a*h*b)*(b*k*c)*(c*l*d)*(d*m*a)=h*k*l*m := by grind

/-- Telescopic four-step product identity on a commuting scalar
model; the norm estimate in the text uses the same ordered expansion
in a noncommuting matrix algebra, bounded by unitary neighbors. -/
theorem four_step_bound_num (a b c d p q r s : R) :
    a*b*c*d-p*q*r*s=(a-p)*b*c*d+p*(b-q)*c*d+
      p*q*(c-r)*d+p*q*r*(d-s) := by grind

/-- Relative to a fixed spectral bound B and gap g, the locality
series contracts by q=1−g²/B². -/
theorem gap_ratio (b g q : R) (h : b^2*q=b^2-g^2) :
    b^2*(1-q)=g^2 := by grind
end LQG.Kinematics.KS.SolderedWilsonGap
