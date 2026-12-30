import Std
namespace LQG.Canonical.HybridPhysicalClock
open Lean.Grind Std
variable {R : Type} [Field R]
theorem split (u v:R): (u-v)^2-(u+v)^2= -4*u*v := by grind
theorem branches (x d:R)(shell:x^2=d^2):x=d ∨ x= -d := by
 have z:(x-d)*(x+d)=0 := by grind
 by_cases p:x=d
 · exact Or.inl p
 · right
   have nx:x-d≠0:=by intro k; apply p; grind
   have h2:=Field.mul_inv_cancel nx
   have k:=congrArg (fun a:R=>(x-d)⁻¹*a) z
   have k2:=congrArg (fun t:R=>t*(x+d)) h2
   grind
theorem secant (d x γ k h:R) (p:2*γ^2*k=x^2) (q:2*γ^2*h=d^2) :
 2*γ^2*(k-h)=(x-d)*(x+d) := by grind
theorem clock (g lam ω f : R) (p:ω^2= -(2*g^2*lam)) :
 -(ω^2*f)=2*g^2*(lam*f) ∧ -((-ω)^2*f)=2*g^2*(lam*f) := by rw [show (-ω)^2=ω^2 by grind,p]; constructor <;> grind
#print axioms split
#print axioms secant
#print axioms clock
end LQG.Canonical.HybridPhysicalClock
