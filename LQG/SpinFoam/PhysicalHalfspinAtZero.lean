import Lean
namespace LQG.SpinFoam.PhysicalHalfspinAtZero
open Lean.Grind
variable {K : Type} [CommRing K]
def standard3 (p x : K) := 3*p+x
def symmetric3 (t p x : K) := (1+2*t)*p-t*x
theorem gap (t p x : K) :
 standard3 p x-symmetric3 t p x=2*(1-t)*p+(1+t)*x := by
 unfold standard3 symmetric3; grind only
theorem magneticExtreme (h : K) :
 2*(h^2+4*h+1)=2*(h+1)^2+4*h := by grind only
theorem wignerScalar (h : K) : (h+1)^2-4*h=(h-1)^2 := by grind only
#print axioms gap
end LQG.SpinFoam.PhysicalHalfspinAtZero
