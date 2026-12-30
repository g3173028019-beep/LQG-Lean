import Std
namespace LQG.Canonical.WilsonAreaAiry
open Lean.Grind Std
variable {R:Type} [Field R]
def mass : List R→R
 | []=>0
 | x::xs=>x^2+mass xs
def overlap (p:R):List R→R
 | []=>0
 | x::xs=>p*x+overlap x xs
def energy (p:R):List R→R
 | []=>p^2
 | x::xs=>(x-p)^2+energy x xs
def tent6 (p:R):List R→R
 | []=>2*p^2
 | x::xs=>2*(p^2+p*x+x^2)+tent6 x xs
theorem dirichlet (p:R)(xs:List R):energy p xs=p^2+2*mass xs-2*overlap p xs := by
 induction xs generalizing p with
 | nil => dsimp [energy,mass,overlap]; grind
 | cons x xs ih => rw [energy,mass,overlap,ih]; grind
theorem interpolation (p:R)(xs:List R):tent6 p xs+energy p xs=3*p^2+6*mass xs := by
 induction xs generalizing p with
 | nil => dsimp [tent6,energy,mass]; grind
 | cons x xs ih => have h:=ih x; dsimp only [tent6,energy,mass]; grind
#print axioms dirichlet
#print axioms interpolation
end LQG.Canonical.WilsonAreaAiry
