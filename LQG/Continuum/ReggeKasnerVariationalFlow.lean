import LQG.Continuum.ReggeKasnerPrismAction
/-! Momentum and lapse of the reduced Lorentzian prism action. In one opposite
pair put r²=1−b²−c², A=atan(bc/r), B=artanh b, C=artanh c. The momenta
of F=rA−bC−cB simplify dramatically: F_b=−bA/r−C and F_c=−cA/r−B.
Below the differentiation identities are cleared without cancelling a
possible singular denominator. Genuine real branch derivatives are in
ReggeKasnerPhysicalAngles. The discrete variational equations and the
energy propagation identity do not presuppose the Einstein equations. -/
namespace LQG.Continuum.KasnerPrism
open Lean.Grind Std
variable {R:Type} [CommRing R]
def pairAction (r an b c eb ec:R):R:=r*an-b*ec-c*eb
def firstMom (b an ir ec:R):R:= -b*an*ir-ec
/-- The inverse factors ir=1/r and ib=1/(1−b²) need only be
introduced on the regular branch. -/
theorem geometric_variation (r an b c ib ir eb ec:R)
 (unitR:r*ir=1):
 let dr:= -b*ir
 let da:=c*ib*ir
 let db:=ib
 dr*an+r*da-ec-c*db=firstMom b an ir ec:=by
 unfold firstMom;grind
/-- Independent facewise lapse derivative: temporal strut has the
same curvature angle divided, rather than multiplied, by its normalized
area; both boost terms cancel. -/
theorem exact_lapse (r an b c ir eb ec:R)(unitR:r*ir=1)(rr:r^2=1-b^2-c^2):
 pairAction r an b c eb ec-
 b*firstMom b an ir ec-c*firstMom c an ir eb=an*ir:=by
 unfold pairAction firstMom
 have h:(r^2+b^2+c^2)*ir=ir:=by rw [rr];grind
 have G:r^2*ir=r:=by grind
 grind
def dot3 (p q:V3 R):R:=p.x*q.x+p.y*q.y+p.z*q.z
def hess3 (d xy xz yz:V3 R)(a:V3 R):V3 R:=
 ⟨d.x*a.x+xy.x*a.y+xz.x*a.z,xy.y*a.x+d.y*a.y+yz.y*a.z,
   xz.z*a.x+yz.z*a.y+d.z*a.z⟩
def mx (M:V3 (V3 R))(p:V3 R):V3 R:=
 ⟨dot3 M.x p,dot3 M.y p,dot3 M.z p⟩
def add3 (p q:V3 R):V3 R:=⟨p.x+q.x,p.y+q.y,p.z+q.z⟩
def scale (c:R)(p:V3 R):V3 R:=⟨c*p.x,c*p.y,c*p.z⟩
def zero3:V3 R:=⟨0,0,0⟩
def momDot (a u:V3 R)(gv gq:V3 (V3 R)):V3 R:=add3 (mx gv a) (mx gq u)
def el (lq mDot:V3 R):V3 R:=sub lq mDot
def lapseDot (u a lq lv mDot:V3 R):R:=
 (dot3 lq u+dot3 lv a)-(dot3 a lv+dot3 u mDot)
theorem exact_first_integral_identity (u a lq lv mDot:V3 R):
 lapseDot u a lq lv mDot=dot3 u (el lq mDot):=by
 simp only [lapseDot,dot3,el,sub];grind
theorem constraint_propagation (u a lq lv:V3 R)(gv gq:V3 (V3 R))
 (ev:momDot a u gv gq=lq):
 lapseDot u a lq lv (momDot a u gv gq)=0:=by
 rw [exact_first_integral_identity,ev];simp only [dot3,el,sub];grind
/-- Twice the midpoint discrete Legendre momenta. For a finite proper
time step its internal spatial equation matches the two momenta,
rather than falsely setting the zero-lapse constraint to a constant
between steps. Temporal stationarity is a separate equation. -/
def incoming (v x:V3 R)(h:R):V3 R:=sub (scale 2 v) (scale h x)
def outgoing (v x:V3 R)(h:R):V3 R:=add3 (scale 2 v) (scale h x)
theorem discrete_endpoint_action_derivative (vm xm vp xp dq:V3 R)(hm hp:R):
 dot3 dq (sub (outgoing vm xm hm) (incoming vp xp hp))=
 (hm*dot3 xm dq+2*dot3 vm dq)+(hp*dot3 xp dq-2*dot3 vp dq):=by
 simp only [dot3,outgoing,incoming,scale,add3,sub];grind

/-- Physical continuum field: each row comes from the other two
directions' accelerations. det M=2xyz, nonzero at all nondegenerate
Cauchy tori, including edges aligning with negative Kasner exponents. -/
def einsteinMass (q:V3 R):V3 (V3 R):=
 ⟨⟨0,q.z,q.y⟩,⟨q.z,0,q.x⟩,⟨q.y,q.x,0⟩⟩
def determinant (m:V3 (V3 R)):R:=
 m.x.x*(m.y.y*m.z.z-m.y.z*m.z.y)
 -m.x.y*(m.y.x*m.z.z-m.y.z*m.z.x)
 +m.x.z*(m.y.x*m.z.y-m.y.y*m.z.x)
def cof (q:V3 R):V3 (V3 R):=
 ⟨⟨-q.x^2,q.x*q.y,q.x*q.z⟩,⟨q.x*q.y,-q.y^2,q.y*q.z⟩,
 ⟨q.x*q.z,q.y*q.z,-q.z^2⟩⟩
theorem invertible_leading_system (q a:V3 R):
 determinant (einsteinMass q)=2*q.x*q.y*q.z ∧
 mx (cof q) (mx (einsteinMass q) a)=scale (2*q.x*q.y*q.z) a:=by
 simp only [determinant,einsteinMass,mx,cof,dot3,scale,V3.mk.injEq];grind
def force (v:V3 R):V3 R:=⟨v.y*v.z,v.x*v.z,v.x*v.y⟩
def einstein (q v a:V3 R):V3 R:=add3 (mx (einsteinMass q) a) (force v)
def normalResidual (q v:V3 R):R:=dot3 q (force v)
theorem real_einstein_rows (q v a:V3 R):
 einstein q v a=⟨q.z*a.y+q.y*a.z+v.y*v.z,q.z*a.x+q.x*a.z+v.x*v.z,
 q.y*a.x+q.x*a.y+v.x*v.y⟩:=by
 simp only [einstein,add3,mx,einsteinMass,dot3,force,V3.mk.injEq];grind
theorem derivative_normal (q v a:V3 R):
 3*v.x*v.y*v.z+q.x*(a.y*v.z+v.y*a.z)+q.y*(a.x*v.z+v.x*a.z)+
 q.z*(a.x*v.y+v.x*a.y)=dot3 v (einstein q v a):=by
 rw [real_einstein_rows];simp only [dot3];grind
#print axioms geometric_variation
#print axioms exact_lapse
#print axioms constraint_propagation
#print axioms discrete_endpoint_action_derivative
#print axioms invertible_leading_system
end LQG.Continuum.KasnerPrism
