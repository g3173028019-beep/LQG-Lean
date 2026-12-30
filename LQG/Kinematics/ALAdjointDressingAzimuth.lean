import LQG.Kinematics.WilsonPetalOrientation
/-! Actual adjoint axes of two SU(2) holonomies, at a relative
polar angle and azimuth. No weak derivative or finite energy is
assumed here: the finite-rotation cost is exact. -/
namespace LQG.Kinematics.AdjointDressing
open Lean.Grind
open LQG.Kinematics.PetalOrientation (V)
variable {R:Type} [CommRing R]
def axis:V R:=⟨0,0,1⟩
def radial (c s:R):V R:=⟨c,s,0⟩
def normal (c s:R):V R:=⟨-s,c,0⟩
def polar (u v c s:R):V R:=⟨u*c,u*s,v⟩
theorem eqVec {x y:V R}(hx:x.x=y.x)(hy:x.y=y.y)(hz:x.z=y.z):x=y:=by
 rcases x with ⟨_,_,_⟩;rcases y with ⟨_,_,_⟩;congr
theorem cross_actual (u v c s:R):
 (axis:V R).cross (polar u v c s)=(normal c s).scale u:=by
 apply eqVec <;> dsimp [axis,polar,normal,V.scale,V.cross] <;> grind
theorem frame_actual {c s:R}(h:c*c+s*s=1):
 (axis:V R).dot (radial c s)=0 ∧ (radial c s).dot (normal c s)=0 ∧
 (normal c s).dot (axis:V R)=0 ∧ (normal c s).dot (normal c s)=1 ∧
 (radial c s).dot (radial c s)=1 ∧ V.vol axis (radial c s) (normal c s)=1:=by
 dsimp [axis,radial,normal,V.vol,V.dot,V.cross]
 grind
def sqdist (v w:V R):R:=(v.x-w.x)^2+(v.y-w.y)^2+(v.z-w.z)^2
/-- With cos δ and sin δ given by k and t, respectively, this is
the actual chordal change of the unit magnetic dressing. -/
theorem magnetic_chord {c s k t:R}(h:c*c+s*s=1)(p:k*k+t*t=1):
 sqdist (normal (k*c-t*s) (t*c+k*s)) (normal c s)=2*(1-k):=by
 have z:((k-1)^2+t^2)*(c*c+s*s)=2*(1-k):=by rw [h];grind
 dsimp [sqdist,normal];grind
/-- Physical body frame written by its internal Cartesian rows. -/
structure Rows (R:Type) where
 x:V R
 y:V R
 z:V R
def rotate (k t:R)(q:Rows R):Rows R:=
 ⟨(q.x.scale k).plus (q.y.scale (-t)),(q.x.scale t).plus (q.y.scale k),q.z⟩
def distance (p q:Rows R):R:=sqdist p.x q.x+sqdist p.y q.y+sqdist p.z q.z
theorem rotation_cost (p:Rows R)(k t:R):
 distance (rotate k t p) p=((k-1)^2+t^2)*(p.x.dot p.x+p.y.dot p.y):=by
 dsimp [distance,rotate,sqdist,V.dot,V.scale,V.plus];grind
/-- The two unit rows need not be oriented along either loop.
Every SO(3) body frame pays the same azimuthal chordal cost. -/
theorem complete_chord (p:Rows R){k t:R}(h:k*k+t*t=1)
 (hx:p.x.dot p.x=1)(hy:p.y.dot p.y=1):
 distance (rotate k t p) p=4*(1-k):=by rw [rotation_cost,hx,hy];grind
def azimuthVelocity (q:Rows R):Rows R:=⟨q.y.neg,q.x,V.zero⟩
theorem derivative_cost (q:Rows R)(hx:q.x.dot q.x=1)(hy:q.y.dot q.y=1):
 let w:=azimuthVelocity q;w.x.dot w.x+w.y.dot w.y+w.z.dot w.z=2:=by
 dsimp [azimuthVelocity,V.dot,V.neg,V.zero] at *;grind
#print axioms cross_actual
#print axioms complete_chord
#print axioms derivative_cost
end LQG.Kinematics.AdjointDressing
