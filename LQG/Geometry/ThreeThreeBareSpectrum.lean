import Std
namespace LQG.Geometry.ThreeThreeBareSpectrum
open Lean.Grind
variable {R:Type} [CommRing R]
theorem third_flux (s c x y u z w:R) (h:s*y+c*x=s*u+c*x) (n:x^2+y^2+z^2=x^2+u^2+w^2):s*(z-w)*(z+w)=0:=by
 have e:s*(y-u)=0:=by grind
 have v:=congrArg (fun t:R=>t*(y+u)) e;grind
def nu (a b:Fin 4):Int:=5*(a.val:Int)-(b.val:Int)-6
theorem table : ∀m:Fin 10,(∃a b:Fin 4,(nu a b).natAbs=m.val) ↔ m.val∈([1,2,3,4,6,7,8,9]:List Nat):=by decide +kernel
theorem six : ∀a b:Fin 4,nu a b%6=0 ↔ (a=0∧b=0)∨(a=3∧b=3):=by decide +kernel
theorem nine : ∀a b:Fin 4,nu a b%9=0 ↔ (a=0∧b=3)∨(a=3∧b=0):=by decide +kernel
def except (a b:Fin 4):Rat:=((a.val:Rat)-(b.val:Rat))/(3-(a.val:Rat)-(b.val:Rat))
theorem special : ∀a b:Fin 4,(0<except a b ∧ except a b<1) ↔ (a=1∧b=0)∨(a=2∧b=3):=by decide +kernel
theorem boundary (c:R):(c^2-4*c-3)*(1+5*c)-3*(1-c)*(7-c)*(1+c)=2*(2+c)^2*(c-3):=by grind
theorem norm_num (s:R) (h:s^2=3):(s-6)*(-s-6)=33:=by grind
def jet (g t:R):R:=t^3+g*t^2-t-g
theorem choose (g:R):jet g 1=0 ∧ jet g (-1)=0 ∧ jet g (-g)=0 ∧ jet g g=2*g*(g^2-1):=by simp only [jet];repeat' constructor <;> grind
#print axioms six
#print axioms choose
end LQG.Geometry.ThreeThreeBareSpectrum
