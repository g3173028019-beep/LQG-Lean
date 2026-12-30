import LQG.Geometry.WilsonAreaClosure
namespace LQG.Geometry.ReggeBoundaryPhase
open Lean.Grind LQG.Geometry.HaarTangentGeometry LQG.Geometry.WilsonAreaClosure
variable {R:Type} [CommRing R]
theorem rotation (n t w:V R):dot (cross n t) (cross w t)=norm t*dot n w-dot n t*dot w t:=by simp only [cross,dot,norm];grind
theorem twist (a b da db:R)(n v:V R)(hn:dot n n=1)(hv:dot n v=0):dot n (mult (a,times (-b) n) (da,plus (times db n) (times b v))).2=a*db-b*da:=by
 have h:dot n (mult (a,times (-b) n) (da,plus (times db n) (times b v))).2=(a*db-b*da)*dot n n+a*b*dot n v:=by simp only [mult,times,plus,minus,dot,cross];grind
 rw [h,hn,hv];grind
theorem area (a d:R) (h:4*a^2*d=a^4+3):a^2*(4*d-a^2)=3:=by grind
theorem bulk (x u z:R) (h:3*u=3-2*x) (hz:(9-x)*z=9-7*x):3*((5+u)*z-(7*u-1))=0:=by have k:=congrArg (fun b:R=>b*z) h;grind
theorem rank (x y z:R) (h:x+y=0) (i:y+z=0) (j:z+x=0):2*x=0 ∧ 2*y=0 ∧ 2*z=0:=by grind
#print axioms rotation
#print axioms twist
#print axioms bulk
end LQG.Geometry.ReggeBoundaryPhase
