import Std
/-! Lorentzian rectangular Bianchi-I Regge prism (Gentle 1208.1502 §§3–4).
We use cell side lengths, the central proper time h, and half-slopes
u,v,w of the three moving sides. The side walls are true affine
hyperplanes in one flat Minkowski block. The six curvature hinges,
including the three spacelike rectangles, enter the action. Its
boundary-corrected value is an EXACT midpoint action at finite step:
no small-slope assumption, Taylor formula, or Kasner equation.
Trigonometric functions on the physical branch are attached separately. -/
namespace LQG.Continuum.KasnerPrism
open Lean.Grind Std
structure V4 (R:Type) where
 t:R
 x:R
 y:R
 z:R
structure V3 (R:Type) where
 x:R
 y:R
 z:R
variable {R:Type} [CommRing R]
def mink (p q:V4 R):R:= -p.t*q.t+p.x*q.x+p.y*q.y+p.z*q.z
def timeLine (u:V3 R):V4 R:=⟨1,u.x,u.y,u.z⟩
def level:V4 R:=⟨1,0,0,0⟩
def xLine:V4 R:=⟨0,1,0,0⟩
def yWall (v:R):V4 R:=⟨v,0,1,0⟩
def zWall (w:R):V4 R:=⟨w,0,0,1⟩
def gram (p q:V4 R):R:=mink p p*mink q q-(mink p q)^2
/-- Same normals give the travelling time hinge, the orthogonal
Euclidean angle, and the boost to the upper constant-t hyperplane.
A cyclic permutation gives the remaining two orientations. -/
theorem physical_hinges (u:V3 R) :
 mink (timeLine u) (timeLine u) = -1+u.x^2+u.y^2+u.z^2 ∧
 mink (yWall u.y) (timeLine u)=0 ∧ mink (zWall u.z) (timeLine u)=0 ∧
 gram xLine (timeLine u)= -(1-u.y^2-u.z^2) ∧
 mink (yWall u.y) (yWall u.y)=1-u.y^2 ∧
 mink (yWall u.y) (zWall u.z)= -u.y*u.z ∧
 gram (yWall u.y) (zWall u.z)=1-u.y^2-u.z^2 ∧
 mink level (zWall u.z) = -u.z := by
 simp only [mink,timeLine,yWall,zWall,gram,xLine,level]; grind
/-- In particular arctan(v*w/r), r²=1-v²-w², is the signed angle
π/2−θ on this acute branch (Gram determinant strictly positive):
sin²+cos²=1 with positive scale. -/
theorem gram_complement (v w:R) :
 (1-v^2)*(1-w^2)-(v*w)^2=1-v^2-w^2:=by grind

def minus (m h u:V3 R):V3 R:=⟨m.x-h.x*u.x,m.y-h.y*u.y,m.z-h.z*u.z⟩
def leftEnd (m:V3 R)(h:R)(u:V3 R):V3 R:=minus m ⟨h,h,h⟩ u
def rightEnd (m:V3 R)(h:R)(u:V3 R):V3 R:=leftEnd m (-h) u
/-- Space-hinge area times its cardinal boost. Components are
paired with opposite normal directions rather than their own edges. -/
def boostArea (q e:V3 R):R:=q.x*q.y*e.z+q.x*q.z*e.y+q.y*q.z*e.x
def timed (m area theta:V3 R):R:=
 m.x*area.x*theta.x+m.y*area.y*theta.y+m.z*area.z*theta.z
def sub (p q:V3 R):V3 R:=⟨p.x-q.x,p.y-q.y,p.z-q.z⟩
theorem balance_at_corner (q eF eP:V3 R):
 boostArea q (sub eF eP)=boostArea q eF-boostArea q eP:=by
 simp only [boostArea,sub];grind
/-- At a vertex, twice this difference is the actual boost defect.
The face is counted once per cell in a periodically identified slice. -/
def bulkKinetic (m u area theta e:V3 R):R:=
 m.x*(area.x*theta.x-u.y*e.z-u.z*e.y)+
 m.y*(area.y*theta.y-u.x*e.z-u.z*e.x)+
 m.z*(area.z*theta.z-u.x*e.y-u.y*e.x)
theorem exact_midpoint (m u area theta e:V3 R)(h:R):
 4*h*timed m area theta-
 2*(boostArea (rightEnd m h u) e-boostArea (leftEnd m h u) e)=
 4*h*bulkKinetic m u area theta e:=by
 simp only [bulkKinetic,timed,boostArea,rightEnd,leftEnd,minus];grind
structure Slab (R:Type) where
 mid : V3 R
 vel : V3 R
 norm : V3 R
 quarter : V3 R
 boost : V3 R
 step : R
def entry (s:Slab R):V3 R:=leftEnd s.mid s.step s.vel
def exitPoint (s:Slab R):V3 R:=rightEnd s.mid s.step s.vel
def timePart (s:Slab R):R:=4*s.step*timed s.mid s.norm s.quarter
def reduced (s:Slab R):R:=4*s.step*bulkKinetic s.mid s.vel s.norm s.quarter s.boost
def cornerPart (s t:Slab R):R:=2*boostArea (exitPoint s) (sub t.boost s.boost)
def chain : Slab R → List (Slab R) → Prop
 | _,[]=>True
 | s,t::ts=>exitPoint s=entry t ∧ chain t ts
def lastOne : Slab R → List (Slab R) → Slab R
 | s,[]=>s
 | _,t::ts=>lastOne t ts
def actual : Slab R → List (Slab R) → R
 | s,[]=>timePart s
 | s,t::ts=>timePart s+cornerPart s t+actual t ts
def midpointS : Slab R → List (Slab R) → R
 | s,[]=>reduced s
 | s,t::ts=>reduced s+midpointS t ts
private theorem one (s:Slab R) : timePart s -
 2*(boostArea (exitPoint s) s.boost-boostArea (entry s) s.boost)=reduced s:=
 exact_midpoint .. 
theorem true_action (s:Slab R)(ss:List (Slab R))(H:chain s ss):
 actual s ss=midpointS s ss+
 2*(boostArea (exitPoint (lastOne s ss)) (lastOne s ss).boost-
    boostArea (entry s) s.boost):=by
 induction ss generalizing s with
 | nil=>simp only [actual,midpointS,lastOne];grind only [one s]
 | cons t ts ih=>
   obtain ⟨matchEnd,tailOK⟩:=H
   have I:=ih t tailOK
   have base:=one s
   simp only [actual,midpointS,lastOne,cornerPart,balance_at_corner]
   rw [←matchEnd] at I
   grind
#print axioms physical_hinges
#print axioms exact_midpoint
#print axioms true_action
end LQG.Continuum.KasnerPrism
