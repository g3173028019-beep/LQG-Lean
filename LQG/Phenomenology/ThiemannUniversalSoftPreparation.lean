import Std

/-! The constant physical h=√|n| ψ sequence solves every original
exterior row at zero.  Its only errors on the parity-even full tape are
the two original sign-crossing rows, giving a boundary-independent
physical soft-clock preparation rather than a choice of remote wall. -/
namespace LQG.Phenomenology.ThiemannUniversalSoftPreparation
open Std Lean.Grind

def c0 (g : Rat) : Rat := (1-3*g)/2
def c2 (g : Rat) : Rat := -(1+g)/4

theorem midpoint_tail (g n : Rat) :
  c2 g*(n-1) + g*(n-1/2) + c0 g*n + g*(n+1/2) + c2 g*(n+1)=0 := by
  unfold c2 c0; grind

/-- Exact absolute midpoint at n=a and n=−(1−a), 0<a<1/2;
both second-neighbor directions are retained. -/
theorem center_source (g a : Rat) :
  c2 g*(1-a)+g*(1/2-a)+c0 g*a+g*(1/2+a)+c2 g*(1+a)
  = (g-1)/2+c0 g*a := by unfold c2 c0; grind

theorem adjacent_source (g a : Rat) :
  c2 g*(2-a)+g*(3/2-a)+c0 g*(1-a)+g*(1/2-a)+c2 g*a
  = -(1+g)*a/2 := by unfold c2 c0; grind

/-- Exact action on the spatial quadratic Taylor polynomial; x y below
are the first and second derivatives of the physical h envelope. -/
theorem second_order_row (g n v x y : Rat) :
  c2 g*(n-1)*(v-2*x+2*y) + g*(n-1/2)*(v-x+y/2) + c0 g*n*v
  + g*(n+1/2)*(v+x+y/2) + c2 g*(n+1)*(v+2*x+2*y)
  = -(n*y+x) := by unfold c2 c0; grind

/-- Convert -(n h''+h') to the second derivative of the logarithmic
envelope.  A bound on the first derivative alone loses a full order. -/
theorem logarithmic_cancellation (n h1 h2 f1 f2 : Rat)
    (h : n*h1=f1) (hh : n*n*h2=f2-f1) : n*(n*h2+h1)=f2 := by grind

end LQG.Phenomenology.ThiemannUniversalSoftPreparation
#print axioms LQG.Phenomenology.ThiemannUniversalSoftPreparation.center_source
#print axioms LQG.Phenomenology.ThiemannUniversalSoftPreparation.second_order_row
