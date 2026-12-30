import Lean
namespace LQG.SpinFoam.VirtualTriangleSymbol
open Lean.Grind
variable {K : Type} [CommRing K]
def sq (v : K×K) := v.1^2+v.2^2
def plus (u v : K×K) : K×K := (u.1+v.1,u.2+v.2)
def cross (u v : K×K) := u.1*v.2-u.2*v.1
def inner (u v : K×K) := u.1*v.1+u.2*v.2
theorem virtualPolarization (u v : K×K) : sq (plus u v)-sq u-sq v=2*inner u v := by simp only [sq,plus,inner]; grind only
theorem physicalTriangleCone (u v : K×K) :
 4*sq u*sq v-(sq (plus u v)-sq u-sq v)^2=(2*cross u v)^2 := by
 simp only [sq,plus,cross]; grind only
theorem trivalentMinor (a b c d : K) : (a*c)*(b*d)-(a*d)*(b*c)=0 := by grind only
#print axioms physicalTriangleCone
end LQG.SpinFoam.VirtualTriangleSymbol
