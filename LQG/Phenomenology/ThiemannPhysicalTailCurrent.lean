import Std
/-! Real algebra of the original five coefficient volume recurrence at
positive scalar energy. Its two square-summable tail modes carry opposite,
nonvanishing boundary currents.  The statement about full domains and
generic physical clocks is analytical, not a finite-volume diagonalization. -/
namespace LQG.Phenomenology.ThiemannPhysicalTailCurrent
open Std Lean.Grind

/-- Principal Laurent symbol, as a polynomial in cos(theta). -/
def bulk (g c : Rat) := (1-3*g)/2+2*g*c-(1+g)*(2*c^2-1)/2
theorem bulk_factors (g c : Rat) :
  bulk g c=(1-c)*(1-g+(1+g)*c) := by dsimp [bulk]; grind

/-- Exact second shift moment sum_d c_d d² from the original two distances.
The indicial equation at z=1 is not the one at the two simple carriers. -/
def firstIndicial (s : Rat) := s*(s-1)/2+s/2
theorem double_root_indicial (g s : Rat) :
  (2*g-2*(1+g))*firstIndicial s= -s^2 := by dsimp [firstIndicial]; grind
theorem descending_solve (s j : Rat) :
  -(s-j)^2+s^2=j*(2*s-j) := by grind

/-- For a simple Laurent root the order 1/n coefficient is proportional
to (s+1/2) times its nonvanishing angular derivative. -/
theorem simple_root_exponent (s slope : Rat) (hs : slope≠0)
    (h : (s+1/2)*slope=0) : s= -1/2 := by
  rcases Rat.mul_eq_zero.mp h with h | h <;> grind

/-- On the two square-summable modes the physical boundary current comes
from one nearest-neighbor and TWO next-neighbor crossings of the cut. -/
def portCurrent (g c sint : Rat) :=
  2*g*sint-2*((1+g)/4)*(2*(2*c*sint))
theorem exact_current (g c sint : Rat) (h : (1+g)*c=g-1) :
  portCurrent g c sint = 2*sint := by
  dsimp [portCurrent]
  have hx := congrArg (fun x : Rat => x*sint) h
  grind

theorem sine_margin (g c : Rat) (h : (1+g)*c=g-1) :
  (1+g)^2*(1-c^2)=4*g := by
  have hh := congrArg (fun x : Rat => x^2) h
  grind

/-- After subtracting the first column and eliminating rows of the
confluent 4x4 matrix at 1,1,z,w, this exact 2x2 minor remains. -/
def confluentMinor (z w : Rat) :=
 (z^2-2*z+1)*(w^3-3*w+2)-(w^2-2*w+1)*(z^3-3*z+2)
theorem four_tail_independence_kernel (z w : Rat) :
  confluentMinor z w=(z-1)^2*(w-1)^2*(w-z) := by
  dsimp [confluentMinor]; grind

theorem boundary_pair_separates (current plus minus : Rat)
    (hc : current ≠ 0) (p : current*plus=0) (m : (-current)*minus=0) :
    plus=0 ∧ minus=0 := by
  rcases Rat.mul_eq_zero.mp p with hp | hp <;> rcases Rat.mul_eq_zero.mp m with hm | hm <;> grind

end LQG.Phenomenology.ThiemannPhysicalTailCurrent
#print axioms LQG.Phenomenology.ThiemannPhysicalTailCurrent.exact_current
#print axioms LQG.Phenomenology.ThiemannPhysicalTailCurrent.four_tail_independence_kernel
