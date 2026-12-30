import LQG.Kinematics.ALTorusTwistedChargeLittleGroup
/-! A true local micro-loop can read a distant coarse Wilson loop if the
refined vacuum contains a correlation. Pointwise averaging over ±1,
±i,±j,±k Haar symmetries establishes both the vacuum normalization
and the exact conditional mixed half-trace without assuming a Gaussian.
A Hellinger identity and the real remote flux Dirichlet defect quantify
the cost of persistent refinements. -/
namespace LQG.Kinematics.HiddenLoopVacuum
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.TorusTwistCharge (qi qj qk)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def signs (f:R→R)(z:R):R:=f z+f (-z)
def orbit (f:R→R)(q:Spin R):R:=
 signs f q.val.s+signs f (qi.prod q.val).s+signs f (qj.prod q.val).s+signs f (qk.prod q.val).s
def density (e x y:R):R:=1+e*x*y
theorem exact_haar_orbit (e x:R)(q:Spin R):
 orbit (density e x) q=8 ∧ orbit (fun y=>y*density e x y) q=2*e*x ∧
 orbit (fun y=>y^2*density e x y) q=2:=by
 have unit:=q.property
 dsimp [orbit,density,signs,qi,qj,qk,Q.prod,V.dot,Q.norm] at *;grind
/-- The common four-probe rate in the complete physical Hellinger/Bures
overlap. The positive square roots obey pointwise this exact identity;
Haar yields a quadratic cost even when small couplings tend to zero. -/
theorem hellinger (e x z y a b:R)
 (p:a^2=density e x y)(q:b^2=density e z y):
 (a-b)^2*(a+b)^2=e^2*(x-z)^2*y^2:=by dsimp [density] at p q;grind
theorem loss (a b c:R)(unit:a+b=2):1-c=(a+b-2*c)/2:=by grind
theorem fisher (e x y a b da db:R)
 (p:a^2=density e x y)(q:b^2=density e x (-y))
 (sa:2*a*da=e*y)(sb:2*b*db= -e*y):
 2*a^2*b^2*(da^2+db^2)=e^2*y^2:=by
 dsimp [density] at p q
 have l:=congrArg (fun z:R=>z*z) sa
 have r:=congrArg (fun z:R=>z*z) sb
 have l':=congrArg (fun z:R=>z*b^2) l;have r':=congrArg (fun z:R=>z*a^2) r
 grind
theorem score_center (e y a b da db:R)(p:2*a*da=e*y)(m:2*b*db= -e*y):
 a*da+b*db=0:=by grind
theorem distant_casimir (q:Spin R):
 (q.val.v.x/2)^2+(q.val.v.y/2)^2+(q.val.v.z/2)^2=(1-q.val.s^2)/4:=by
 have unit:=q.property;dsimp [Q.norm,V.dot] at unit;grind
/-- Actual Casimir-weighted remote score for a fresh spin-half loop.
The derivative is calculated before Haar integration. -/
theorem distant_field (q:Spin R)(y e a da:R)(s:2*a*da=e*y):
 16*a^2*((q.val.v.x*da/2)^2+(q.val.v.y*da/2)^2+(q.val.v.z*da/2)^2)=
 e^2*y^2*(1-q.val.s^2):=by
 have u:=q.property;dsimp [Q.norm,V.dot] at u
 have v:=congrArg (fun z:R=>z*z) s
 have g:=congrArg (fun z:R=>z*(1-q.val.s^2)) v
 grind
#print axioms exact_haar_orbit
#print axioms hellinger
#print axioms fisher
#print axioms distant_field
end LQG.Kinematics.HiddenLoopVacuum
