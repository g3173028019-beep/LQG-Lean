import Std.Tactic
/-! Exact upper-half-space energy and the unique serial subdivision
law used to reconstruct real SU(2) Gauss fluxes from complex graph
labels. An invariant boundary alone need not yield finite equilibrium. -/
namespace LQG.Kinematics.HyperbolicGaussBalance
open Lean.Grind
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
structure P (R:Type) where
 x:R
 y:R
 z:R
def coshD (p q:P R):R:=((p.x-q.x)^2+(p.y-q.y)^2+p.z^2+q.z^2)/(2*p.z*q.z)
def level (p q:P R):R:=(p.z^2+q.z^2)/(2*p.z*q.z)
def affine (a b s u v:R)(p:P R):P R:=⟨a*p.x-b*p.y+u,b*p.x+a*p.y+v,s*p.z⟩
def height (s:R)(p:P R):P R:=⟨p.x,p.y,s*p.z⟩
private theorem posSq (x:R):0≤x^2:=by
 by_cases h:0≤x
 · have v:=OrderedRing.mul_nonneg h h;grind
 · have v:=OrderedRing.mul_nonneg (show 0≤ -x by grind) (show 0≤ -x by grind);grind
private theorem no_square (x:R)(h:x^2=0):x=0:=by
 apply Classical.byContradiction;intro k
 by_cases z:0<x
 · have a:=OrderedRing.mul_pos z z;grind
 · have j:0< -x:=by grind
   have a:=OrderedRing.mul_pos j j;grind
theorem affine_isometry (a b s u v:R)(unit:s^2=a^2+b^2)(sn:s≠0)(p q:P R)(p0:p.z≠0)(q0:q.z≠0):
 coshD (affine a b s u v p) (affine a b s u v q)=coshD p q:=by
 dsimp [affine,coshD];grind
theorem horizontal_excess (p q:P R)(p0:p.z≠0)(q0:q.z≠0):
 2*p.z*q.z*(coshD p q-level p q)=(p.x-q.x)^2+(p.y-q.y)^2:=by
 dsimp [coshD,level];grind
theorem excess_vanish (p q:P R)(p0:p.z≠0)(q0:q.z≠0):
 coshD p q=level p q ↔ p.x=q.x ∧ p.y=q.y:=by
 have z:=horizontal_excess p q p0 q0
 have a:=posSq (p.x-q.x);have b:=posSq (p.y-q.y)
 constructor
 · intro h;rw [h] at z
   have j:=no_square (p.x-q.x) (by grind)
   have k:=no_square (p.y-q.y) (by grind)
   grind
 · rintro ⟨h,k⟩;rw [h,k] at z;grind
theorem cusp_escape (s:R)(s0:s≠0)(p q:P R)(p0:p.z≠0)(q0:q.z≠0):
 s^2*(coshD (height s p) (height s q)-level p q)=coshD p q-level p q:=by
 have l:level (height s p) (height s q)=level p q:=by dsimp [level,height];grind
 have u:=horizontal_excess (height s p) (height s q) (by dsimp [height];grind) (by dsimp [height];grind)
 rw [l] at u
 have v:=horizontal_excess p q p0 q0
 change 2*(s*p.z)*(s*q.z)*(coshD (height s p) (height s q)-level p q)=(p.x-q.x)^2+(p.y-q.y)^2 at u
 have n:2*p.z*q.z≠0:=by grind
 grind
theorem serial_defect (a b r t:R)(a0:a≠0)(b0:b≠0)(ab:a+b≠0):
 r^2/a+t^2/b-(r+t)^2/(a+b)=(b*r-a*t)^2/(a*b*(a+b)):=by grind
theorem serial_equal (a b l r t:R)(a0:0<a)(b0:0<b)(sum:l=r+t)
 (exact:r^2/a+t^2/b=l^2/(a+b)):r=a*l/(a+b) ∧ t=b*l/(a+b):=by
 have dx:=serial_defect a b r t (by grind) (by grind) (by grind)
 rw [←sum,exact] at dx
 have n:a*b*(a+b)≠0:=by grind
 have k: (b*r-a*t)^2=0:=by
   have h:=congrArg (fun u:R=>u*(a*b*(a+b))) dx
   grind
 have q:=no_square (b*r-a*t) k
 clear dx k n exact
 have ab:a+b≠0:=by grind
 constructor <;>grind
#print axioms affine_isometry
#print axioms excess_vanish
#print axioms cusp_escape
#print axioms serial_equal
end LQG.Kinematics.HyperbolicGaussBalance
