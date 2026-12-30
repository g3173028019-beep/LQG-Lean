import LQG.Kinematics.AnalyticMeshManifoldPathCylinder
/-! A vertex Gauss map is an arbitrary SU(2) frame at *physical points*.
Act on the true graph's independent Haar coordinates, not independently on
overlapping path readings. Equal supports have identical canonical physical
ends, reversed representatives included, and whole-path covariance follows
pointwise from subdivision. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws HaarCircuit
open LQG.Kinematics.PetalOrientation (Spin)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es:List (Edge S R)}
attribute [local instance] Classical.propDecidable
def orderEnds (x y:P):P×P:=if along x y then (x,y) else (y,x)
theorem unorderedEnds {a b:P}(ne:a≠b):orderEnds a b=orderEnds b a:=by
 unfold orderEnds;rw [along_flip ne];cases along a b <;> rfl
def Cell.ends {G:Graph es}(c:Cell G):P×P:=orderEnds (c.edge.path c.atom.lo) (c.edge.path c.atom.hi)
theorem ends_key {G:Graph es}(a b:Cell G)(same:a.key=b.key):a.ends=b.ends:=by
 rcases matched_orientation a.atom b.atom a.edge.embedded (converse_key _ _ same) with h|h
 · dsimp only [Cell.ends];rw [h.1,h.2]
 · dsimp only [Cell.ends];rw [h.1,h.2];exact (unorderedEnds (separated_ends b.atom b.edge.embedded)).symm
def frames (D:Graph es)(g:P→Spin R)(k:P→Prop):Spin R×Spin R:=
 if hit:∃c:Cell D,c.key=k then let c:=Classical.choose hit;(g c.ends.1,g c.ends.2) else (1,1)
theorem frame_at (D:Graph es)(g:P→Spin R)(c:Cell D):frames D g c.key=(g c.ends.1,g c.ends.2):=by
 have hit:∃e:Cell D,e.key=c.key:=⟨c,rfl⟩
 dsimp only [frames];rw [dite_eq_left hit,ends_key _ c (Classical.choose_spec hit)]
def vertexMove (D:Graph es)(g:P→Spin R)(A:(P→Prop)→Spin R)(k:P→Prop):Spin R:=
 let p:=frames D g k;p.1*A k*p.2⁻¹
theorem cell_move (D:Graph es)(g:P→Spin R)(A:(P→Prop)→Spin R)(c:Cell D):
 (fromBank (vertexMove D g A)).onAtom c.atom=
 g (c.edge.path c.atom.lo)*(fromBank A).onAtom c.atom*(g (c.edge.path c.atom.hi))⁻¹:=by
 change signed c.orientation (vertexMove D g A c.key)=g _*signed c.orientation (A c.key)*(g _)⁻¹
 simp only [vertexMove,frame_at,Cell.ends,orderEnds,Cell.orientation]
 cases along (c.edge.path c.atom.lo) (c.edge.path c.atom.hi) <;> simp only [signed,Bool.false_eq_true,if_false,if_true,inv_mul,inv_inv,assoc]
theorem transport_move (D:Graph es)(g:P→Spin R)(A:(P→Prop)→Spin R)(e:Edge S R)(em:e∈es)
 {l h:R}(T:Tree e.path D.marks l h):(fromBank (vertexMove D g A)).transport T=
 g (e.path l)*(fromBank A).transport T*(g (e.path h))⁻¹:=by
 induction T with
 | leaf a=>simpa only [Oriented.leaf] using cell_move D g A ⟨e,em,a⟩
 | join T U ht hu=>rw [Oriented.join,Oriented.join,ht,hu];simp only [assoc,inv_left]
theorem graph_gauge (D:Graph es)(g:P→Spin R)(x:Tuple (Spin R) (width D))(e:Edge S R)(em:e∈es):
 query D (vector D (vertexMove D g (coordinates D x))) e em=
 g (e.path 0)*query D x e em*(g (e.path 1))⁻¹:=by
 rw [read_vector];exact transport_move D _ _ e em (D.trees e em)
#print axioms frame_at
#print axioms graph_gauge
end LQG.Kinematics.AnalyticMesh.AtlasGeom
