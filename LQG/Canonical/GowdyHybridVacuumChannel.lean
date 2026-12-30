import Std
namespace LQG.Canonical.HybridVacuumChannel
open Lean.Grind Std
variable {R : Type} [Field R]
theorem spinHop (n e : R) : 4*(n+1)*(n+e)-(2*n+e)*(2*n+e+2)=e*(2-e) := by grind
theorem ladder (n e u v b : R) (hop : u^2=(n+1)*(n+e))
 (ratio : (n+1)*v^2=(n+e)*b^2) : (u*v)^2=((n+e)*b)^2 := by
 have h:=congrArg (fun x:R=>x*v^2) hop
 have k:=congrArg (fun x:R=>(n+e)*x) ratio
 grind
theorem coherentRow (n e z b l r lo hi : R)
 (left : l*lo=n*b) (right : r*hi=(n+e)*b) :
 b*(n*(1-z^2)-e*z^2)=l*lo-r*hi*z^2 := by rw [left,right]; grind
theorem bottom (e a z r b h : R) (ladder : r*b=e) : -(e*a*z*h)= -((r*b)*a*z*h) := by rw [ladder]
theorem probability (n e u v p z y:R) (ratio:(n+1)*v^2=(n+e)*u^2) (t:z^2=1-p) :
 (n+1)*(v*z*y)^2=(n+e)*(1-p)*(u*y)^2 := by
 have h:=congrArg (fun x:R=>x*z^2*y^2) ratio
 have k:=congrArg (fun x:R=> (n+e)*x*(u*y)^2) t
 grind
theorem orthogonalError (d b normSq : R) : (d^2+b^2*normSq)-d^2=b^2*normSq := by grind
#print axioms spinHop
#print axioms ladder
#print axioms coherentRow
#print axioms probability
end LQG.Canonical.HybridVacuumChannel
