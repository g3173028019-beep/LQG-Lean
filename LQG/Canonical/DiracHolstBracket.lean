import Std
namespace LQG.Canonical.DiracHolstBracket
open Lean.Grind Std
abbrev Ket := Bool×Bool×Fin 4
def act (i:Fin 3)(k:Ket):Ket :=
 if i=0 then (!k.1,!k.2.1,k.2.2)
 else if i=1 then (!k.1,!k.2.1,k.2.2+(if k.2.1 then 3 else 1))
 else (!k.1,k.2.1,k.2.2+(if k.2.1 then 2 else 0))
def minus (k:Ket):Ket := (k.1,k.2.1,k.2.2+2)
def five (k:Ket):Ket := (!k.1,k.2.1,k.2.2)
theorem clifford : ∀ (a b:Fin 3)(p s:Bool)(v:Fin 4),
 if a=b then act a (act b (p,s,v))=(p,s,v) else act a (act b (p,s,v))=minus (act b (act a (p,s,v))) := by decide +kernel
theorem chirality : ∀ (a:Fin 3)(p s:Bool)(v:Fin 4), act a (five (p,s,v))=five (act a (p,s,v)) := by decide +kernel
variable {R:Type} [Field R]
def lag (x κ A J U Z:R):R := U^2-2*x*U*Z-Z^2-2*κ*(A*U-J*Z)
theorem station (x κ A J U Z:R)(a:U-x*Z=κ*A)(b:x*U+Z=κ*J):
 (1+x^2)*U=κ*(A+x*J) ∧ (1+x^2)*Z=κ*(J-x*A) := by
 have h:=congrArg (fun t:R=>x*t) a; have k:=congrArg (fun t:R=>x*t) b; constructor <;> grind
theorem contact (x κ A J U Z:R)(a:U-x*Z=κ*A)(b:x*U+Z=κ*J):
 (1+x^2)*lag x κ A J U Z= -(κ^2*(A^2+2*x*A*J-J^2)) := by
 have h:=congrArg (fun t:R=>U*t) a; have k:=congrArg (fun t:R=>Z*t) b
 have app:lag x κ A J U Z= -κ*(A*U-J*Z):=by unfold lag; grind
 obtain ⟨p,q⟩:=station x κ A J U Z a b
 have g:=congrArg (fun t:R=>κ*A*t) p; have j:=congrArg (fun t:R=>κ*J*t) q
 rw [app]; grind
theorem boostWard (a u v b w:R):( -w*u)*b+a*(-w*v)-((-w*a)*v+u*(-w*b))=0 := by grind
theorem defect (ct cs a u v b w:R):ct*((-w*u)*b+a*(-w*v))+cs*((-w*a)*v+u*(-w*b))= -(ct+cs)*w*(u*b+a*v) := by grind
#print axioms clifford
#print axioms contact
#print axioms boostWard
end LQG.Canonical.DiracHolstBracket
