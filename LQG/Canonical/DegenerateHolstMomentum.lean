import Std
namespace LQG.Canonical.DegenerateHolstMomentum
open Lean.Grind Std
abbrev I := Fin 3
def d (i j:I):Int := if i=j then 1 else 0
def sg (i j:I):Int := if i=j then 0 else if i<j then 1 else -1
def ep (i j k:I):Int := sg i j*sg i k*sg j k
theorem curlRow : ∀ a m n k:I,
 ep a 0 k*ep 0 m n+ep a 1 k*ep 1 m n+ep a 2 k*ep 2 m n=d a n*d k m-d a m*d k n := by decide +kernel
variable {R:Type} [Field R]
def e2 (a b c:R):R := a*b+b*c+c*a
theorem branches (f:R): e2 (2*f) (2*f) (-f)=0 ∧ e2 f f f=3*f^2 := by unfold e2; constructor <;> grind
def br (p q r s:R):R×R := (p*r-q*s,p*s+q*r)
theorem holonomyRank (x:R) :
 let b:=br 1 x 1 x
 let c:=br b.1 b.2 b.1 b.2
 b.1*c.2-b.2*c.1=2*x*(1+x^2)^2 := by dsimp [br]; grind
theorem symplecticPair (x s t:R):x*(s-x*t)-(t+x*s)= -(1+x^2)*t := by grind
#print axioms curlRow
#print axioms holonomyRank
end LQG.Canonical.DegenerateHolstMomentum
