import Std
namespace LQG.Canonical.TorusThreeFlatRigging
open Lean.Grind Std
variable {R : Type} [Field R]
def norm2 (a b : R) : R := a^2+b^2
theorem minor (a b c d : R) : norm2 (a*c-b*d) (a*d+b*c)=norm2 a b * norm2 c d := by unfold norm2; grind
def cofactors (a b c p q r : R) : R :=
 p*q*(c*c+a*c+b*c)+q*r*(a*a+a*b+a*c)+r*p*(b*b+a*b+b*c)
theorem complexNormal (a b c p q r : R) : cofactors a b c p q r=(a+b+c)*(q*r*a+r*p*b+p*q*c) := by
 unfold cofactors; grind
def weight (a b c x y z : R) : R := x*a+y*b+z*c
theorem anisotropic (a b c x y z : R) : (a-c)*(weight c b a x y z-weight a b c x y z)=(z-x)*(a-c)^2 := by
 unfold weight; grind
theorem firstFourier (a b c : R) : (1-2*a)*((1-a+b+c)-(a+b+c))=(1-2*a)^2 := by grind
#print axioms complexNormal
#print axioms anisotropic
end LQG.Canonical.TorusThreeFlatRigging
