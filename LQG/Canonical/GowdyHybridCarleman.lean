import Std
namespace LQG.Canonical.HybridCarleman
open Lean.Grind Std
variable {R : Type} [Field R]
def flux (x y u v:R):R := x*v-y*u
theorem reverse (x y u v : R) : flux x y u v= -(flux u v x y) := by unfold flux; grind
theorem imaginaryRow (a b d x y u v s t : R)
 (re : a*u+b*s+d*x= -y) (im : a*v+b*t+d*y=x) :
 a*flux x y u v+b*flux x y s t=x^2+y^2 := by
 have p:=congrArg (fun z:R=>y*z) re; have q:=congrArg (fun z:R=>x*z) im; unfold flux; grind
def partialSum (f : Nat→R) : Nat→R | 0=>0 | n+1=>partialSum f n+f n
theorem current (mass j:Nat→R) (bal:∀n,j (n+1)-j n=mass n) (n:Nat) :
 partialSum mass n=j n-j 0 := by
 induction n with
 | zero=>simp [partialSum] <;> grind
 | succ n ih=>rw [partialSum,ih]; have z:=bal n; grind
theorem cubeRate (v p q:R) (u:v*(p^3-q^3)=2) : v*(p-q)*(p^2+p*q+q^2)=2 := by grind
#print axioms imaginaryRow
#print axioms current
#print axioms cubeRate
end LQG.Canonical.HybridCarleman
