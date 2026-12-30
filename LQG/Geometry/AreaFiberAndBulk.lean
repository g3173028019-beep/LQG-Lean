import Std
namespace LQG.Geometry.AreaFiberAndBulk
open Lean.Grind
variable {R : Type} [CommRing R]
def elim (c x y z : R) : R := let d := c^2+x-y-z; (d^2+4*c^2*x-4*y*z)^2-16*c^2*d^2*x
theorem pedal (x y z : R) : elim (x+y+z) (x^2) (y^2) (z^2) = 0 := by simp only [elim]; grind
theorem heron (a b c:R) : (a^2-b^2-c^2)^2-4*b^2*c^2 = -(a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c) := by grind
def detH (a b c p q r : R) : R := a*b*c+2*p*q*r-a*r^2-b*q^2-c*p^2
theorem adj_col (a b c p q r : R) : let x:=b*c-r^2; let y:=q*r-p*c; let z:=p*r-b*q; a*x+p*y+q*z=detH a b c p q r ∧ p*x+b*y+r*z=0 ∧ q*x+r*y+c*z=0 := by dsimp only [detH]; constructor <;> grind
theorem folded : detH (1:Int) 2 1 1 0 1=0 ∧ (2:Int)*1-1^2=1 ∧ (0:Int)*1-1*1= -1 ∧ (1:Int)*1-2*0=1 := by decide +kernel
theorem impulse : (3:Rat)/4*(3*(9/4:Rat))^2/(1-(1/4:Rat)^2)=729/20 := by decide +kernel
#print axioms pedal
#print axioms adj_col
end LQG.Geometry.AreaFiberAndBulk
