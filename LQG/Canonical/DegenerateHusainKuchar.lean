import Std
namespace LQG.Canonical.DegenerateHusainKuchar
open Lean.Grind Std
abbrev I := Fin 3
def d (i j:I):Int := if i=j then 1 else 0
def sg (i j:I):Int := if i=j then 0 else if i<j then 1 else -1
def ep (i j k:I):Int := sg i j*sg i k*sg j k
theorem ricciContraction : ∀ a b m n:I,
 ep 0 a m*ep 0 b n+ep 1 a m*ep 1 b n+ep 2 a m*ep 2 b n=d a b*d m n-d a n*d m b := by decide +kernel
variable {R:Type} [Field R]
def e2 (a b c d e f:R):R := a*b+b*c+c*a-d^2-e^2-f^2
theorem smoothLift (s:R):e2 1 0 s 0 0 0=s := by unfold e2; grind
theorem sheet (a b c d e f:R):2*((a+b+c)^2-3*e2 a b c d e f)=(a-b)^2+(b-c)^2+(c-a)^2+6*(d^2+e^2+f^2) := by unfold e2; grind
theorem rescale (x y r a b c d e f:R)(h:(1+y^2)*r^2=1+x^2):
 (1+y^2)*e2 (r*a) (r*b) (r*c) (r*d) (r*e) (r*f)=(1+x^2)*e2 a b c d e f := by
 calc
  _=((1+y^2)*r^2)*e2 a b c d e f := by unfold e2; grind
  _=_ := by rw [h]
#print axioms ricciContraction
#print axioms sheet
#print axioms rescale
end LQG.Canonical.DegenerateHusainKuchar
