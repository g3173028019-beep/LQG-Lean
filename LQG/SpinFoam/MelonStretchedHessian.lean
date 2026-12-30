import Lean
namespace LQG.SpinFoam.MelonStretchedHessian
open Lean.Grind
variable {K : Type} [CommRing K]
def sq (x : K×K) := x.1*x.1+x.2*x.2
def sub (x y : K×K) : K×K := (x.1-y.1,x.2-y.2)
def lin (a b : K) (x y : K×K) : K×K := (a*x.1+b*y.1,a*x.2+b*y.2)
def wedge (x y : K×K) := x.1*y.2-x.2*y.1
theorem variance (a b : K) (x y : K×K) :
 (a+b)*(a*sq x+b*sq y)-sq (lin a b x y)=a*b*sq (sub x y) := by
  simp only [sq,sub,lin]; grind only
theorem berry_zero (a b : K) (x y : K×K) :
 a*wedge (lin a b x y) x+b*wedge (lin a b x y) y=0 := by
  simp only [lin,wedge]; grind only
def flux (m x y z t w : K) := (m-x-y, x-z-t, y+t-w, z+w-m)
theorem fourth_row (m x y z t w : K) : let q := flux m x y z t w; q.1+q.2.1+q.2.2.1+q.2.2.2=0 := by
  simp only [flux]; grind only
/-- A dependent combination of the rows at vertices 2,3,4 vanishes on columns 13,14,23 only if its three multipliers vanish (edge 12 was fixed). -/
theorem anchored_rank (u v w : K) (h13 : v=0) (h14 : w=0) (h23 : u-v=0) : u=0 ∧ v=0 ∧ w=0 := by grind only
#print axioms variance
#print axioms fourth_row
end LQG.SpinFoam.MelonStretchedHessian
