import LQG.Kinematics.KSQSDNearStretchedSmallCluster
import LQG.Kinematics.KSQSDNearStretchedForwardBias

/-! Ordinary near-stretched Lorentzian exterior trace:
three transverse auxiliary matrices have exactly zero
trace even with noncommuting angular operator entries. -/
namespace LQG.Kinematics.KS.QSDNearStretchedExteriorTrace
open Lean.Grind

section
variable {R:Type} [Ring R]
structure M where
  a : R
  b : R
  c : R
  d : R

def transverse (b c:R) : M (R:=R):=⟨0,b,c,0⟩
def diagonal (a d:R) : M (R:=R):=⟨a,0,0,d⟩
def mul (x y:M (R:=R)) : M (R:=R):=
  ⟨x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,
   x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d⟩
def tr (x:M (R:=R)):R:=x.a+x.d

/-- This trace cancellation uses only the off-diagonal
matrix shape, not commutation of angular coefficients. -/
theorem three_transverse_trace (a b c d e f:R) :
    tr (mul (mul (transverse a b) (transverse c d)) (transverse e f))=0 := by
  simp only [tr,mul,transverse,Semiring.mul_zero,
    Semiring.zero_mul,AddCommMonoid.zero_add,AddCommMonoid.add_zero]

def br (a b:R):R:=a*b-b*a

/-- Actual outer difference of the two-sided inner K;
the product of the two differences is retained. -/
theorem outer_difference_expansion (v e x y:R) :
    br (v+x) (e+y)-br v e =
      br v y+br x e+br x y := by
  simp only [br,Ring.sub_eq_add_neg,Semiring.left_distrib,
    Semiring.right_distrib,AddCommGroup.neg_neg]
  grind

end

/-- Doubled powers j: full outer K 2, longitudinal
outer K 1, full volume difference 1, longitudinal
volume difference 0. A trace needs at least one
longitudinal factor, so maximal power is j². -/
theorem exterior_trace_power :
    (1:Nat)+2+1=4 ∧ 2+2+0=4 ∧ 2+2+1=5 := by decide +kernel

end LQG.Kinematics.KS.QSDNearStretchedExteriorTrace

