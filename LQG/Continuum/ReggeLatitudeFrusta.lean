import Std
/-! Nontrivial spatial refinement beyond an integrated Gauss–Bonnet
count. Inscribe a surface of latitude rings in a round two-sphere.
Adjacent regular m-gons are joined by planar isosceles trapezoids;
their diagonal subdivision changes neither area nor intrinsic angles.
Compute wedge cosines from actual chords and the exact squared area
of an entire band. This is the algebraic part; sin/cos specialisation
and limiting curvature are in ReggeLatitudeMeasures. -/
namespace LQG.Continuum.LatitudeRegge
open Std Lean.Grind
variable {R:Type} [CommRing R]
structure V (R:Type) where
 x:R
 y:R
 z:R
def sub (a b:V R):V R:=⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def scale (c:R)(a:V R):V R:=⟨c*a.x,c*a.y,c*a.z⟩
def dot (a b:V R):R:=a.x*b.x+a.y*b.y+a.z*b.z
/-- At longitude zero the m-gon neighbour is at azimuth ±2alpha,
where alpha=pi/m. No tangent or continuum approximation is made. -/
def base (r z:R):V R:=⟨r,0,z⟩
def adjacent (r z a c sign:R):V R:=⟨r*(c*c-a*a),sign*2*r*a*c,z⟩
def rim (a c sign:R):V R:=⟨-a,sign*c,0⟩
theorem chord (r z a c sign:R)(circ:a*a+c*c=1):
 sub (adjacent r z a c sign) (base r z)=scale (2*r*a) (rim a c sign):=by
 simp only [sub,adjacent,base,scale,rim,V.mk.injEq];grind
theorem rim_unit (a c sign:R)(circle:a*a+c*c=1)(orientation:sign*sign=1):
 dot (rim a c sign) (rim a c sign)=1:=by simp only [dot,rim];grind

/-- Latitudes t-d,t+d with q=cos t,u=sin t,k=cos d,v=sin d.
The actual meridian chord is 2Rv times (q,0,-u). -/
def low (rad q u k v:R):V R:=⟨rad*(u*k-q*v),0,rad*(q*k+u*v)⟩
def high (rad q u k v:R):V R:=⟨rad*(u*k+q*v),0,rad*(q*k-u*v)⟩
def merid (q u:R):V R:=⟨q,0,-u⟩
theorem meridian (rad q u k v:R):
 sub (high rad q u k v) (low rad q u k v)=scale (2*rad*v) (merid q u):=by
 simp only [sub,high,low,scale,merid,V.mk.injEq];grind
theorem meridian_unit (q u:R)(circle:q*q+u*u=1):dot (merid q u) (merid q u)=1:=by
 simp only [dot,merid];grind
/-- Each vertex in a nonpolar ring has two copies of each wedge.
The dot products determine the ACTUAL acos openings at its corners. -/
theorem both_corners (a c sign qp up qn un:R):
 dot (rim a c sign) (scale (-1) (merid qp up))=a*qp ∧
 dot (rim a c sign) (merid qn un)= -a*qn:=by simp only [dot,rim,merid,scale];grind

def faceHeightSq (rad q u k v c:R):R:=
 let L:=low rad q u k v;let H:=high rad q u k v
 (c*(H.x-L.x))^2+(H.z-L.z)^2
theorem height (rad q u k v c a:R)(cc:c*c+a*a=1)(qc:q*q+u*u=1):
 faceHeightSq rad q u k v c=(2*rad*v)^2*(1-a*a*q*q):=by
 have h:c*c*q*q+u*u=1-a*a*q*q:=by
   have z:=congrArg (fun x=>x*q*q) cc;grind
 dsimp only [faceHeightSq,low,high]; rw [←h];grind
/-- The width endpoints are 2r·sin(alpha), and the total band has
m such faces. Squared ratio to its actual smooth spherical band is
(m·sin(alpha)/pi)^2 cos(d)^2 (1 - sin(alpha)^2 cos(t)^2).
This formula is uniform even at a cap ending at a pole. -/
def polyAreaSq (m rad q u k v c a:R):R:=
 (m*a*((low rad q u k v).x+(high rad q u k v).x))^2*faceHeightSq rad q u k v c
def smoothArea (pi rad q u k v:R):R:=2*pi*rad*((low rad q u k v).z-(high rad q u k v).z)
theorem area_ratio_squared (m pi rad q u k v c a:R)(cc:c*c+a*a=1)(qc:q*q+u*u=1):
 pi^2*polyAreaSq m rad q u k v c a=
 (smoothArea pi rad q u k v)^2*(m*a)^2*k^2*(1-a*a*q*q):=by
 rw [polyAreaSq,height _ _ _ _ _ _ _ cc qc];dsimp only [smoothArea,low,high];grind

def ringDefects (twoM:R)(prev:R):List R→R
 | []=>0
 | h::L=>twoM*(prev-h)+ringDefects twoM h L
def endSlope (prev:R):List R→R
 | []=>prev
 | h::L=>endSlope h L
/-- From the actual wedge arccosines, a whole ring has deficit
2 m (asin(s cos t_prev)-asin(s cos t_next)). Include the north cone;
the exact cumulative curvature depends only on the last midpoint. -/
theorem cap_telescope (pi twoM b:R)(S:List R):
 2*pi-twoM*b+ringDefects twoM b S=2*pi-twoM*endSlope b S:=by
 induction S generalizing b with
 | nil=>simp only [ringDefects,endSlope];grind
 | cons h S ih=>have e:=ih h;simp only [ringDefects,endSlope];grind
theorem full_sphere (pi twoM b:R)(S:List R):
 2*pi-twoM*b+ringDefects twoM b S+(2*pi+twoM*endSlope b S)=4*pi:=by
 rw [cap_telescope];grind
#print axioms area_ratio_squared
#print axioms cap_telescope
end LQG.Continuum.LatitudeRegge
