import Std
open Lean.Grind
namespace LQG.Canonical.CubicDustMarkedTranslation

/-- Finite scalar-character sum. The base field need not be rational, so
roots of arbitrary order can be used in the representation-theory reading. -/
def characterSum {R : Type} [Field R] (z : R) : Nat → R
  | 0 => 0
  | k+1 => characterSum z k + z^k

theorem telescope {R : Type} [Field R] (z : R) (n : Nat) :
    (z-1)*characterSum z n = z^n-1 := by
  induction n with
  | zero => simp [characterSum, Semiring.pow_zero, Semiring.mul_zero] <;> grind
  | succ n h =>
    rw [characterSum,Semiring.pow_succ]
    calc
      _ = (z-1)*characterSum z n + (z-1)*z^n := by grind
      _ = _ := by rw [h]; grind

/-- The conditional reading cannot depend on a component's unit phase. -/
structure Phase where
  a : Rat
  b : Rat
def weights : List Phase → Rat
  | [] => 0
  | p :: rest => p.a*p.a+p.b*p.b+weights rest
def tagged (r : Rat) : List Phase → Rat
  | [] => 0
  | p :: rest => (p.a*p.a+p.b*p.b)*r+tagged r rest
theorem rephaseHistories (xs : List Phase) (r : Rat) :
    tagged r xs = weights xs * r := by
  induction xs with
  | nil => simp [tagged,weights]
  | cons p rest h => simp only [tagged,weights,h]; grind

/-- The mass shell underlying the lower energy cost of nonzero U(1)
momentum in the separately reduced gravitational wave field. -/
theorem wedgeIdentity (p q a b mu : Rat)
    (ha : a*a=p*p+mu*mu) (hb : b*b=q*q+mu*mu) :
    (a*b)*(a*b)-(p*q+mu*mu)*(p*q+mu*mu) =
      mu*mu*(p-q)*(p-q) := by
  calc
    _ = (a*a)*(b*b)-(p*q+mu*mu)*(p*q+mu*mu) := by grind
    _ = _ := by rw [ha,hb]; grind

theorem classicalExcess (t pd px : Rat) :
    t*(pd*pd+px*px)-2*t*pd*px=t*(pd-px)*(pd-px) := by grind

#print axioms telescope
#print axioms wedgeIdentity
end LQG.Canonical.CubicDustMarkedTranslation
