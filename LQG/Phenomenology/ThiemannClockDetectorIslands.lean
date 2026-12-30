import Std
namespace LQG.Phenomenology.ThiemannClockDetectorIslands
open Std Lean.Grind
theorem forbidden_witness (A C p q : Rat) (hA : 0≤A) (hC : 0≤C)
    (hcs : p*q≤A*C) (hne : C<q) : p≤A := by
  by_cases h : p≤A
  · exact h
  ·
    have x := OrderedRing.mul_pos (show 0<p-A by grind) (show 0<q by grind)
    have y := OrderedRing.mul_nonneg hA (show 0≤q-C by grind)
    grind
def momentPrefix (x E : Rat) : Nat → Rat
| 0 => 0
| n+1 => E*momentPrefix x E n+x^n
theorem all_resolvent_moments (x E : Rat) (n : Nat) :
    (E-x)*momentPrefix x E n=E^n-x^n := by
  induction n with
  | zero => simp [momentPrefix]; grind
  | succ n ih =>
    simp only [momentPrefix,Semiring.pow_succ]
    calc
      _ = E*((E-x)*momentPrefix x E n)+(E-x)*x^n := by grind
      _ = _ := by rw [ih];grind
theorem inverse_sandwich (u v h : Rat) :
    u*v*h=(u^2+v^2)*h/2-(u-v)^2*h/2 := by grind
end LQG.Phenomenology.ThiemannClockDetectorIslands
#print axioms LQG.Phenomenology.ThiemannClockDetectorIslands.forbidden_witness
