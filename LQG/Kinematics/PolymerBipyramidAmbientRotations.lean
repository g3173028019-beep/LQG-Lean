import LQG.Kinematics.PolymerNeighborCommonBonds
import LQG.Kinematics.PolymerTetrahedralCofactors
/-! Actual orientation-preserving analytic isometries of a five-site
triangular bipyramid. A reflection of the common triangle must be
accompanied by an apex exchange to preserve spatial orientation. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial
open Lean.Grind Tetra
variable {R:Type} [CommRing R]
def vertex:Site→V R
 | .a=>⟨1,0,0⟩ | .b=>⟨0,1,0⟩ | .c=>⟨-1,-1,0⟩ | .north=>⟨0,0,1⟩ | .south=>⟨0,0,-1⟩
def rotate (p:V R):V R:=⟨-p.y,p.x-p.y,p.z⟩
def flip (p:V R):V R:=⟨p.x-p.y,-p.y,-p.z⟩
def parity (p:V R):V R:=⟨p.x,p.y,-p.z⟩
def metric (p:V R):R:=p.x*p.x-p.x*p.y+p.y*p.y+p.z*p.z
def cyc:Site→Site | .a=>.b | .b=>.c | .c=>.a | v=>v
def inv:Site→Site | .a=>.a | .b=>.c | .c=>.b | .north=>.south | .south=>.north
theorem anchored (v:Site):rotate (vertex v:V R)=vertex (cyc v) ∧ flip (vertex v:V R)=vertex (inv v):=by
 cases v <;> constructor <;> apply V.ext <;> dsimp [rotate,flip,vertex,cyc,inv] <;> grind
theorem lengths (q:V R):metric (rotate q)=metric q ∧ metric (flip q)=metric q:=by
 dsimp [metric,rotate,flip];grind
theorem group (q:V R):rotate (rotate (rotate q))=q ∧ flip (flip q)=q ∧
 flip (rotate (flip q))=rotate (rotate q):=by
 constructor
 · apply V.ext <;> dsimp [rotate] <;> grind
 · constructor <;> apply V.ext <;> dsimp [flip,rotate] <;> grind
theorem signs (u v w:V R):
 det (rotate u) (rotate v) (rotate w)=det u v w ∧
 det (flip u) (flip v) (flip w)=det u v w ∧
 det (parity u) (parity v) (parity w)= -det u v w:=by
 dsimp [rotate,flip,parity,det,dot,cross];grind
/-- The two actual tetrahedra ABCN, ABCS have opposite orientations
with the same ordered base ABC. The last determinant is not assumed. -/
def minusV (a b:V R):V R:=add a (scale (-1) b)
theorem orientation:
 det (minusV (vertex .b) (vertex .a)) (minusV (vertex .c) (vertex .a)) (minusV (vertex .north) (vertex .a))=(3:R) ∧
 det (minusV (vertex .b) (vertex .a)) (minusV (vertex .c) (vertex .a)) (minusV (vertex .south) (vertex .a))=(-3:R):=by
 dsimp [vertex,minusV,det,cross,dot,scale,add];grind
#print axioms anchored
#print axioms signs
#print axioms orientation
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial
