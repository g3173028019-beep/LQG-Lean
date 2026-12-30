import Std
namespace LQG.Canonical.DegenerateHolstDynamics
open Lean.Grind Std
variable {R:Type} [Field R]
structure Sym (R:Type) where
 a:R
 b:R
 c:R
 d:R
 e:R
 f:R
def e2 (u:Sym R):R:=u.a*u.b+u.b*u.c+u.c*u.a-(u.d^2+u.e^2+u.f^2)
def mix (u v:Sym R):R:=u.a*v.b+v.a*u.b+u.b*v.c+v.b*u.c+u.c*v.a+v.c*u.a-2*(u.d*v.d+u.e*v.e+u.f*v.f)
def shifted (x:R)(u l:Sym R):Sym R:=⟨x*u.a+l.a,x*u.b+l.b,x*u.c+l.c,x*u.d+l.d,x*u.e+l.e,x*u.f+l.f⟩
theorem shiftLaw (x:R)(u l:Sym R):
 e2 u-e2 (shifted x u l)+x*mix u (shifted x u l)=(1+x^2)*e2 u-e2 l := by unfold e2 mix shifted; dsimp; grind
theorem temporal (a b c:R)(two:(2:R)≠0)(h:b+c=0)(j:a+c=0)(k:a+b=0):a=0 ∧ b=0 ∧ c=0 := by
 have zz:(2:R)*a=0:=by grind
 have u:=Field.inv_mul_cancel two
 have p:=congrArg (fun t:R=>(2:R)⁻¹*t) zz
 have q:=congrArg (fun t:R=>t*a) u
 grind
theorem identifiable (x y u v:R)(a:u^2-v^2+2*x*u*v=0)(b:u^2-v^2+2*y*u*v=0):2*u*v*(x-y)=0 := by grind
theorem rankOne (f x:R):e2 (⟨f,0,0,0,0,0⟩:Sym R)=0 ∧ e2 (⟨x*f,0,0,0,0,0⟩:Sym R)=0 := by unfold e2; constructor <;> grind
#print axioms shiftLaw
#print axioms temporal
#print axioms identifiable
end LQG.Canonical.DegenerateHolstDynamics
