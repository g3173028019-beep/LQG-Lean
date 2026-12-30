import Std
namespace LQG.Canonical.HybridLongRange
open Lean.Grind Std
variable {R : Type} [Field R]
theorem screened (n e a E A P sn sp : R)
 (next : 2*a*(n+1)*sn= -(E*A)) (prev : 2*a*n*sp= -(E*P)) :
 2*(n+1)*(E*A+a*((n+e)*sn+n*sp))=
 E*((n+1)*(A-P)-(e-1)*A) := by
 have h:=congrArg (fun x:R=>(n+e)*x) next
 have k:=congrArg (fun x:R=>(n+1)*x) prev
 grind
theorem cosineStep (c d s t:R) (x:c^2+s^2=1) (y:d^2+t^2=1) :
 (c-d)*(c+d)=(t-s)*(t+s) := by grind
theorem phaseUnits (x y u v : R) (p:x^2+y^2=1) (q:u^2+v^2=1) :
 (x*u-y*v)^2+(x*v+y*u)^2=1 := by
 have z:=congrArg (fun t:R=>t*(u^2+v^2)) p; grind
theorem secondMoment (e p x mean variance:R) (m:p*mean=e*x)
 (v:p^2*variance=e*x) (t:p+x=1) :
 p^2*((1+mean)^2+variance)=p^2+2*e*x*p+e^2*x^2+e*x := by
 have h:=congrArg (fun z:R=>z^2) m
 have k:=congrArg (fun z:R=>p*z) m
 grind
#print axioms screened
#print axioms cosineStep
#print axioms secondMoment
end LQG.Canonical.HybridLongRange
