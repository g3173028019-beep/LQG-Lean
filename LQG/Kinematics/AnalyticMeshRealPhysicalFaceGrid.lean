import LQG.Kinematics.AnalyticMeshOpenGridGeometry
import LQG.Kinematics.AnalyticMeshRealNamedFaceLaw
/-! The continuum AL measure evaluated on every adjacent n×n pairwise
incident cell of the same real plane. Edge independence here follows
from the proved geometric endpoint separation, not from pretending the
closed square loops have disjoint boundaries. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate
open Set MeasureTheory
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open LQG.Kinematics.AnalyticMesh.FaceElimination
variable {n:ℕ}
def arc {h:ℝ}(pos:0<h)(e:Grid.Edges n):Arc Three where
 path t:=Tiny.coord (Grid.path h e t)
 continuous:=by cases e with
                 | inl p=>obtain ⟨i,j⟩:=p;dsimp [Tiny.coord,Grid.path,Grid.interp];fun_prop
                 | inr p=>obtain ⟨i,j⟩:=p;dsimp [Tiny.coord,Grid.path,Grid.interp];fun_prop
 embedded:=by intro t u a b eq;exact Grid.embed h pos e t u a b (congrArg vOf eq)
 ordinary:=by
   intro t _
   change RealEdges.germ (Grid.path h e) t ∧ regular (RealEdges.velocity (Grid.path h e) t)
   cases e with
   | inl ij=>rcases ij with ⟨i,j⟩;constructor
             · dsimp [RealEdges.germ,Grid.path,Grid.interp];exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
             · left;simp [RealEdges.velocity,Grid.path,Grid.interp,pos.ne']
   | inr ij=>rcases ij with ⟨i,j⟩;constructor
             · dsimp [RealEdges.germ,Grid.path,Grid.interp];exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
             · right;left;simp [RealEdges.velocity,Grid.path,Grid.interp,pos.ne']
theorem closed {h:ℝ}(pos:0<h)(e:Grid.Edges n):
 (arc pos e).path 0=Tiny.coord (Grid.vertex h ((Grid.primal n).s e)) ∧
 (arc pos e).path 1=Tiny.coord (Grid.vertex h ((Grid.primal n).t e)) :=
 ⟨congrArg Tiny.coord (Grid.starts h e),congrArg Tiny.coord (Grid.ends h e)⟩
theorem disjoint {h:ℝ}(pos:0<h){e d:Grid.Edges n}(ne:e≠d):AtlasGeom.endpointOnly (arc pos e).edge (arc pos d).edge:=by
 intro t u st su eq;exact Grid.separated h pos ne st su (congrArg vOf eq)
def loops {h:ℝ}(pos:0<h)(A:Arc Three→SU2)(f:Grid.Faces n):SU2:=travel (fun e=>A (arc pos e)) (steps (Grid.face f))
theorem square_mesh_joint {h:ℝ}(pos:0<h):
 MeasurePreserving (loops (n:=n) pos) law (graphHaar (Grid.Faces n)):=
 FaceLaw.genuine_faces (Grid.sheet n) _ _ (FaceLaw.arcs_product (arc pos) (fun ne=>disjoint pos ne))
def pitch (k:ℕ):ℝ:=1/(k+1:ℝ)
theorem pitch_pos (k:ℕ):0<pitch k:=by unfold pitch;positivity
def unit_mesh (k:ℕ): (Arc Three→SU2)→Grid.Faces (k+1)→SU2:=loops (pitch_pos k)
theorem unit_joint (k:ℕ):MeasurePreserving (unit_mesh k) law (graphHaar (Grid.Faces (k+1))):=square_mesh_joint _
theorem coordinate_level (h:ℝ)(k:ℕ):Grid.level h k=(k:ℝ)*h:=by induction k with
 | zero=>simp [Grid.level]
 | succ k ih=>simp [Grid.level,ih,Nat.cast_succ];ring
theorem outer_size (k:ℕ):Grid.level (pitch k) (k+1)=1:=by rw [coordinate_level];simp [pitch];field_simp
#print axioms square_mesh_joint
#print axioms unit_joint
end LQG.Kinematics.Graph.ManifoldAL.Plate
