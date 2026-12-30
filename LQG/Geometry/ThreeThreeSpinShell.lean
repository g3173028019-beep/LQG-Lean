import Std
namespace LQG.Geometry.ThreeThreeSpinShell
open Lean.Grind
def spare (i:Fin 3):Fin 3 := if i=1 then 2 else 1
theorem good : ∀ i:Fin 3, i ≠ spare i ∧ spare i ≠ 0 := by decide +kernel
theorem uniform {A:Type} (f:Fin 3→Fin 3→A) (h:∀ i a j b, i≠a → j≠b → f i j=f a b) (i j:Fin 3) : f i j=f 0 0 := (h i (spare i) j (spare j) (good i).1 (good j).1).trans (h (spare i) 0 (spare j) 0 (good i).2 (good j).2)
variable {R:Type} [CommRing R]
theorem third (u v:R) (h:u*v=1) : u^4*v^2=u^2 := by
  calc
    _=u^2*(u*v)^2:=by grind
    _=u^2:=by rw[h];grind
theorem two_thirds (u v:R) (h:u*v=1) : u^10*v^2=u^8 := by
  calc
    _=u^8*(u*v)^2:=by grind
    _=u^8:=by rw[h];grind
theorem readout (x u c:R) (h:3*u=3-2*x) (k:(9-x)*c=9-7*x) : 3*((7-c)*u-1-5*c)=0 := by have d:=congrArg (fun a:R=>a*c) h; grind
def cosine (c:Rat) := (1+5*c)/(7-c)
theorem peaks : cosine (-1/2)= -1/5 ∧ cosine 0=1/7 ∧ cosine (1/2)=7/13 := by decide +kernel
#print axioms uniform
end LQG.Geometry.ThreeThreeSpinShell
