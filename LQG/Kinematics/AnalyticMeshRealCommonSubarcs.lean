import LQG.Kinematics.AnalyticMeshPhysicalGridRefinement
import LQG.Kinematics.AnalyticMeshRealPlateDecorrelation
import LQG.Kinematics.AnalyticMeshManifoldRealPathRelations
/-! Concatenate genuine straight subarcs, a.e. in the one continuum AL
measure, before comparing two different square probes. The actual
affine subedge obtained by the common n m subdivision is identified as
an equality of *paths*, not merely assigned the same endpoints. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate.Common
open Set MeasureTheory
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open LQG.Kinematics.AnalyticMesh.FaceElimination
open LQG.Kinematics.Polymer.Tetra (V)
open CommonGrid (Box Edge word)
def shiftX (vertical:Bool)(x d:ℝ):ℝ:=if vertical then x else x+d
def shiftY (vertical:Bool)(y d:ℝ):ℝ:=if vertical then y+d else y
def xyz (vertical:Bool)(x y d t:ℝ):V ℝ:=⟨shiftX vertical x (d*t),shiftY vertical y (d*t),0⟩
theorem ext_arc {p q:Arc Three}(same:p.path=q.path):p=q:=by cases p;cases q;cases same;rfl
def segmentArc (v:Bool)(x y:ℝ){d:ℝ}(h:0<d):Arc Three where
 path t:=Tiny.coord (xyz v x y d t)
 continuous:=by cases v <;> dsimp [Tiny.coord,xyz,shiftX,shiftY] <;> fun_prop
 embedded:=by
   intro t s _ _ eq;have a:=congrArg (fun z:Three=>z.1) eq;have b:=congrArg (fun z:Three=>z.2.1) eq
   cases v <;> dsimp [Tiny.coord,xyz,shiftX,shiftY] at a b <;> nlinarith
 ordinary:=by
   intro t _
   change RealEdges.germ (xyz v x y d) t ∧ regular (RealEdges.velocity (xyz v x y d) t)
   cases v <;> constructor
   · dsimp [RealEdges.germ,xyz,shiftX,shiftY];exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
   · left;simp [RealEdges.velocity,xyz,shiftX,shiftY,h.ne']
   · dsimp [RealEdges.germ,xyz,shiftX,shiftY];exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
   · right;left;simp [RealEdges.velocity,xyz,shiftX,shiftY,h.ne']
theorem ae_join (v:Bool)(x y:ℝ){a b:ℝ}(ap:0<a)(bp:0<b):
 ∀ᵐ A ∂law,A (segmentArc v x y (add_pos ap bp))=A (segmentArc v x y ap)*A (segmentArc v (shiftX v x a) (shiftY v y a) bp):=by
 let t:=a/(a+b)
 have dn:0<a+b:=add_pos ap bp
 have start:0<t:=div_pos ap dn
 have stop:t<1:=(div_lt_one dn).mpr (by linarith)
 let G:=segmentArc v x y dn
 have l:G.sub (le_refl 0) start stop.le=segmentArc v x y ap:=by
   apply ext_arc;funext u;cases v <;> ext <;> dsimp [G,segmentArc,Arc.sub,Arc.reparam,aff,Tiny.coord,xyz,shiftX,shiftY,t] <;> field_simp <;> ring
 have r:G.sub start.le stop (le_refl 1)=segmentArc v (shiftX v x a) (shiftY v y a) bp:=by
   apply ext_arc;funext u;cases v <;> ext <;> dsimp [G,segmentArc,Arc.sub,Arc.reparam,aff,Tiny.coord,xyz,shiftX,shiftY,t] <;> field_simp <;> ring
 simpa only [l,r,G] using ae_subdivision G t ⟨start,stop⟩
def strip (v:Bool)(x y:ℝ){h:ℝ}(hp:0<h)(n:ℕ):List (Arc Three):=
 (List.range n).map (fun i=>segmentArc v (shiftX v x ((i:ℝ)*h)) (shiftY v y ((i:ℝ)*h)) hp)
theorem ae_strip (v:Bool)(x y:ℝ){h:ℝ}(hp:0<h)(n:ℕ):
 ∀ᵐ A ∂law,A (segmentArc (d:=((n:ℝ)+1)*h) v x y (by positivity))=((strip v x y hp (n+1)).map A).prod:=by
 induction n with
 | zero=>simp [strip,shiftX,shiftY,List.range_succ]
 | succ k ih=>
   have z:0<((k:ℝ)+1)*h:=by positivity
   have j:=ae_join v x y z hp
   filter_upwards [ih,j] with A previous joined
   have length:((k:ℝ)+1)*h+h=(((k+1:ℕ):ℝ)+1)*h:=by push_cast;ring
   rw [length] at joined
   rw [joined,previous,strip,List.range_succ (k+1),List.map_append,List.map_append,List.prod_append]
   simp [strip,Nat.cast_add]
def xy:Edge→ℕ×ℕ | .h x y=>(x,y) | .v x y=>(x,y)
def vertical:Edge→Bool | .h _ _=>false | .v _ _=>true
def unitEdge {h:ℝ}(hp:0<h)(e:Edge):Arc Three:=segmentArc (vertical e) ((xy e).1*h) ((xy e).2*h) hp
def label {n:ℕ}:Grid.Edges n→Edge | .inl (i,j)=>.h i.val j.val | .inr (i,j)=>.v i.val j.val
theorem realized {n:ℕ}{h:ℝ}(hp:0<h)(e:Grid.Edges n):arc hp e=unitEdge hp (label e):=by
 apply ext_arc;funext t;cases e with
 | inl ij=>obtain ⟨i,j⟩:=ij;dsimp [arc,Tiny.coord,Grid.path,Grid.interp,unitEdge,segmentArc,vertical,xy,label,xyz,shiftX,shiftY];simp [coordinate_level]
 | inr ij=>obtain ⟨i,j⟩:=ij;dsimp [arc,Tiny.coord,Grid.path,Grid.interp,unitEdge,segmentArc,vertical,xy,label,xyz,shiftX,shiftY];simp [coordinate_level]
private theorem size {e:Edge}(n:ℕ)(x:(xy e).1<n)(y:(xy e).2<n):∃q:Grid.Edges n,label q=e:=by
 cases e with
 | h a b=>exact ⟨.inl (⟨a,x⟩,⟨b,by change b<n at y;omega⟩),rfl⟩
 | v a b=>exact ⟨.inr (⟨a,by change a<n at x;omega⟩,⟨b,y⟩),rfl⟩
theorem apart {h:ℝ}(hp:0<h){e f:Edge}(ne:e≠f):AtlasGeom.endpointOnly (unitEdge hp e).edge (unitEdge hp f).edge:=by
 let n:ℕ:=(xy e).1+(xy e).2+(xy f).1+(xy f).2+1
 obtain ⟨a,rfl⟩:=size (e:=e) n (by dsimp [n];omega) (by dsimp [n];omega)
 obtain ⟨b,rfl⟩:=size (e:=f) n (by dsimp [n];omega) (by dsimp [n];omega)
 rw [←realized,←realized];exact disjoint hp (fun id=>ne (congrArg label id))
#print axioms ae_strip
#print axioms apart
end LQG.Kinematics.Graph.ManifoldAL.Plate.Common
