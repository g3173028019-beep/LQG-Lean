import Std
namespace LQG.Canonical.MasterGowdyTaubCone
open Lean.Grind Std
variable {R : Type} [Field R]
def ricTT4 (z w s p : R) := -4*z+2*w^2+4*w*s-2*p^2
def ricXX4 (z w s q : R) := 4*z+4*w*s-2*q^2
theorem base (z w s j p q : R) (ht : 4*w*s=p^2+q^2-w^2)
 (hx : 2*w*j=p*q) (hz : 4*z=q^2-p^2+w^2) :
 ricTT4 z w s p=0 ∧ ricXX4 z w s q=0 ∧ 2*w*j-p*q=0 := by
 unfold ricTT4 ricXX4; constructor; · grind
 constructor <;> grind
theorem differentiated (w k p q pt px qx : R) (inv : w*k=1) (wave : pt=qx-w*p) :
 p^2+q^2+2*k*(p*pt+q*px-px*q-p*qx)+w^2=q^2-p^2+w^2 := by
 have h := congrArg (fun t : R => t*(p^2)) inv; grind
theorem fiber (w p pt qx : R) (h : pt=qx-w*p) :
 -(-w^2+pt)+qx-w*(w+p)=0 ∧ -(-w^2-pt)-qx-w*(w-p)=0 := by constructor <;> grind
theorem nullCharges (a b : R) : (-a+b)^2+(a+b)^2=2*(a^2+b^2) ∧ (-a+b)*(a+b)=b^2-a^2 := by constructor <;> grind
#print axioms base
#print axioms differentiated
#print axioms fiber
end LQG.Canonical.MasterGowdyTaubCone
