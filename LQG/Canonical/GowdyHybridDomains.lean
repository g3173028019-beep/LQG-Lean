import Std
namespace LQG.Canonical.HybridDomains
open Lean.Grind Std
variable {R : Type} [Field R]
theorem create (e m w b : R) (u : m*w=1) :
 (e+2*m)*(w*b)-w*(e*b)=2*b := by
 have z:=congrArg (fun x:R=>x*b) u; grind
theorem remove (e m w b : R) (u : m*w=1) :
 (e-2*m)*(w*b)-w*(e*b)= -(2*b) := by
 have z:=congrArg (fun x:R=>x*b) u; grind
theorem squeeze (a b m w : R) (u : m*w=1) :
 (a*m+b*w)^2-(b*w)^2=(a*m)^2+2*a*b := by
 have z:=congrArg (fun x:R=>x*(a*b)) u; grind
theorem separate (a b c d x y p q : R) (s : p=a*x+b*y) (t : q=c*x+d*y) :
 d*p-b*q=(a*d-b*c)*x ∧ a*q-c*p=(a*d-b*c)*y := by
 rw [s,t]; constructor <;> grind
theorem imbalance (x y m : R) : (m*(x+y))^2-4*m^2*x*y=(m*(x-y))^2 := by grind
#print axioms create
#print axioms squeeze
#print axioms separate
end LQG.Canonical.HybridDomains
