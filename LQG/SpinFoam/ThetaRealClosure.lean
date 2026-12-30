import Lean
namespace LQG.SpinFoam.ThetaRealClosure
open Lean.Grind
variable {K : Type} [CommRing K]
theorem momentumFold (a b h : K) : (h-a)*(h-b)-a*b=h*(h-a-b) := by grind only
theorem balancedFold (a b h s : K) (e : h-a-b = -s) :
 (h-a)*(h-b)-a*b= -(h*s) := by rw [momentumFold,e]; grind only
theorem purePole (z x y : K) (e : z^2+x^2+y^2=1) :
 (1-z)*(1+z)=x^2+y^2 := by grind only
theorem singletFrame (w v : K) :
 (1-(2*w-1))^2 + (1-((1-w)*v-w))^2 + (1-(-(1-w)*v-w))^2 =
 4*(1-w)^2 + 2*(1+w)^2 + 2*(1-w)^2*v^2 := by grind only
theorem twoFarNotStrict (a b c s : Nat) (p : c<a+b+s)
 (h : a+b+c=s+2*(a+b)) : False := by omega
theorem weightsDet (x y z t u v : K) (p : t^2=1) (q : u^2=1) (r : v^2=1) :
 t*u*z+t*v*y+u*v*x=(t*u*v)*(t*x+u*y+v*z) := by
 have c1 : t*u*v*(t*x)=u*v*x := by calc
   _=t^2*(u*v*x) := by grind only
   _=_ := by rw [p]; grind only
 have c2 : t*u*v*(u*y)=t*v*y := by calc
   _=u^2*(t*v*y) := by grind only
   _=_ := by rw [q]; grind only
 have c3 : t*u*v*(v*z)=t*u*z := by calc
   _=v^2*(t*u*z) := by grind only
   _=_ := by rw [r]; grind only
 grind only
#print axioms balancedFold
#print axioms weightsDet
end LQG.SpinFoam.ThetaRealClosure
