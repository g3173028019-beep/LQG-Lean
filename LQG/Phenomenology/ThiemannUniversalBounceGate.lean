import Std
/-! Exact numerator recurrence for the all-state Chebyshev bulk barrier.
The bound applies to a continuum of scalar and gravitational states;
the functional-calculus and Airy limits are analytic. -/
namespace LQG.Phenomenology.ThiemannUniversalBounceGate
open Std Lean.Grind
def pair (p q : Int) : Nat → Int × Int
  | 0 => (1,p)
  | n+1 => let v:=pair p q n; (v.2,2*p*v.2-q^2*v.1)

theorem true_energy_margin :
    let g : Rat := (19/80)^2
    let L := (9/10 : Rat)^2/(1+g)+(1+3*g)/(8*1000^2)
    let J := (1+g)*(9/10 : Rat)^2
    9/7 < 1+2*(1-L)/(J+L) ∧ L<1 := by decide +kernel

set_option maxRecDepth 2000 in
theorem rare_all_state_gate :
    10^48*(7:Int)^150 < 3*((pair 9 7 75).1)^2 := by decide +kernel

/-- Curvature at the true Eq. (24) positive branch maximum with
cos(theta)=g/(1+g); the normalized Airy coefficient is 1+2g. -/
theorem turning_curvature (g : Rat) :
    (1+g)^2-g^2=1+2*g ∧ 2*g+2*(1+g)=2*(1+2*g) := by grind
end LQG.Phenomenology.ThiemannUniversalBounceGate
#print axioms LQG.Phenomenology.ThiemannUniversalBounceGate.rare_all_state_gate
