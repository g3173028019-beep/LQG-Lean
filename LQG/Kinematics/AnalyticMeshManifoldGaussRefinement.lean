import LQG.Kinematics.AnalyticMeshManifoldGaussAction
/-! Vertex gauge changes commute *as maps of configuration variables*
with physical graph subdivisions. The rotations on inactive or
duplicated support representatives never introduce a new Haar variable. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws HaarCircuit
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P T:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es ys:List (Edge S R)}
def translated (pair:T→Spin R×Spin R):(bs:List T)→Tuple (Spin R) bs.length→Tuple (Spin R) bs.length
 | [],_=>()
 | c::cs,x=>((pair c).1*x.1*(pair c).2⁻¹,translated pair cs x.2)
theorem translated_pack (pair:T→Spin R×Spin R)(bs:List T)(X:T→Spin R):
 translated pair bs (pack X bs)=pack (fun c=>(pair c).1*X c*(pair c).2⁻¹) bs:=by
 induction bs with
 | nil=>rfl
 | cons c cs ih=>simp only [pack,translated,ih] <;> rfl
def onTuple (D:Graph es)(g:P→Spin R)(x:Tuple (Spin R) (width D)):=translated (fun c:Cell D=>(g c.ends.1,g c.ends.2)) (basisOf D) x
theorem trueTuple (D:Graph es)(g:P→Spin R)(x:Tuple (Spin R) (width D)):
 onTuple D g x=vector D (vertexMove D g (coordinates D x)):=by
 unfold onTuple;generalize eq:coordinates D x=A
 have xv:vector D A=x:=by rw [←eq,vector_surjective]
 rw [←xv];unfold vector;rw [translated_pack]
 apply pack_on;intro c _;change _=vertexMove D g A c.key
 simp only [vertexMove,frame_at]
theorem pointCovariance (D:Graph es)(g:P→Spin R)(x:Tuple (Spin R) (width D))(e:Edge S R)(h:e∈es):
 query D (onTuple D g x) e h=g (e.path 0)*query D x e h*(g (e.path 1))⁻¹:=(congrArg (fun v=>query D v e h) (trueTuple D g x)).trans (graph_gauge D g x e h)
private theorem signed_inj (b:Bool){p q:Spin R}(eq:signed b p=signed b q):p=q:=by
 cases b
 · change p⁻¹=q⁻¹ at eq;have v:=congrArg Inv.inv eq;simpa only [inv_inv] using v
 · exact eq
theorem refinements_intertwine (complete:orderComplete R)(D:Graph es)(F:Graph ys)
 (inc:∀x∈D.marks,x∈F.marks)(extendsE:∀e∈es,e∈ys)(g:P→Spin R)(A:(P→Prop)→Spin R)(c:Cell D):
 projection D inc (vertexMove F g A) c.key=vertexMove D g (projection D inc A) c.key:=by
 let t:=c.tree inc
 let X:=vertexMove F g A
 let C:=projection D inc A
 let P₁:=projection D inc X
 have one: (fromBank P₁).onAtom c.atom=(fromBank X).transport t:=chosen_oriented_value complete inc X c t
 have two:(fromBank C).onAtom c.atom=(fromBank A).transport t:=chosen_oriented_value complete inc A c t
 have middle:=(transport_move F g A c.edge (extendsE _ c.present) t)
 have three:=cell_move D g C c
 apply signed_inj c.orientation
 change (fromBank P₁).onAtom c.atom=(fromBank (vertexMove D g C)).onAtom c.atom
 rw [one,three,two];exact middle
#print axioms pointCovariance
#print axioms refinements_intertwine
end LQG.Kinematics.AnalyticMesh.AtlasGeom
