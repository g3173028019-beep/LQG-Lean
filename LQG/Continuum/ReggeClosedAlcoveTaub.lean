import Init.Grind
/-! Exact finite-difference algebra of the original Lorentzian length-Regge
mode on a spatially closed, mirrored C3 alcove mesh. The 16 input simplex
Grams and the geometric gluing are checked separately, not axiomatized here.
In the charge lemma v is the raw length-square difference divided by lapse. -/
namespace LQG.Continuum.ReggeClosedAlcoveTaub
open Lean Grind

theorem eliminate_slant (a b c d : Rat) (h : 2*c=a+b) :
    2*((a-c)^2+(b-c)^2)-8*d^2*(a^2+b^2)
       =(a-b)^2-8*d^2*(a^2+b^2) := by grind

theorem oscillatory_step (a b c d : Rat)
    (h : (b-a)-8*d^2*b+(b-c)-8*d^2*b=0) :
    c=2*(1-8*d^2)*b-a := by grind

/-- The discrete oscillator has positive static AND velocity lapse cost.
The sum is 8 times minus the physical quadratic lapse row. -/
theorem taub_vanishes_only_trivially (a b v : Rat)
    (h : v^2+8*a^2+8*b^2=0) : a=0 ∧ b=0 ∧ v=0 := by
  have ha : 0≤a^2 := OrderedRing.sq_nonneg
  have hb : 0≤b^2 := OrderedRing.sq_nonneg
  have hv : 0≤v^2 := OrderedRing.sq_nonneg
  have az : a=0 := by
    by_cases hn : a=0
    · exact hn
    · have hp:=OrderedRing.sq_pos hn
      grind
  have bz : b=0 := by
    by_cases hn : b=0
    · exact hn
    · have hp:=OrderedRing.sq_pos hn
      grind
  have vz : v=0 := by
    by_cases hn : v=0
    · exact hn
    · have hp:=OrderedRing.sq_pos hn
      grind
  exact ⟨az,bz,vz⟩

theorem energy_invariant (a b c k : Rat) (step : c=2*k*b-a) :
    b^2+c^2-2*k*b*c=a^2+b^2-2*k*a*b := by grind

theorem velocity_correction (a b d v : Rat) (vel : d*v=b-a) :
    d^2*(v^2+8*a^2+8*b^2)
    =(a^2+b^2-2*(1-8*d^2)*a*b)+8*d^2*(b-a)^2 := by grind

theorem three_equal_costs (x y z : Rat) (next : 16*z=31*y-16*x)
    (first : x^2=y^2) (last : z^2=y^2) : y=0 := by
  have fx : (x-y)*(x+y)=0 := by grind
  have fz : (z-y)*(z+y)=0 := by grind
  rcases Rat.mul_eq_zero.mp fx with hx|hx <;>
    rcases Rat.mul_eq_zero.mp fz with hz|hz <;> grind

theorem reflection_eliminates_even_cross (odd even : Rat) :
    (odd+even)^2+(-odd+even)^2=2*odd^2+2*even^2 := by grind

#print axioms taub_vanishes_only_trivially
end LQG.Continuum.ReggeClosedAlcoveTaub
