import LQG.Kinematics.AnalyticMeshManifoldSubpathCylinders
/-! Actual finite queries respect parameter reversals and endpoint-fixing
monotone reparametrizations. In particular independent Haar samples are
not assigned to distinct functions on the unit interval that run along
the same physical oriented arc. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es:List (Edge S R)}(G:Graph es)
theorem same_tree_values {f g:R→P}{m:List P}{l h x y:R}(A:Tree f m l h)(B:Tree g m x y)
 (path:f=g)(lo:l=x)(hi:h=y)(W:Oriented P R):W.transport A=W.transport B:=by
 subst g;subst x;subst y;exact W.tree_independent A B
theorem geometry_reverses (e b:Edge S R)(em:e∈es)(bm:b∈es)(eq:b.path=flip e.path)(W:Oriented P R):
 W.transport (G.trees b bm)=(W.transport (G.trees e em))⁻¹:=by
 let T:=G.trees e em
 have same:=same_tree_values (G.trees b bm) (mirrorTree T) eq (by grind) (by grind) W
 rw [same,←word_on_tree W,mirror_symbols,evaluate_reversed W _ (proper_word T e.embedded),word_on_tree]
theorem geometry_reparam (e b:Edge S R)(em:e∈es)(bm:b∈es)(rise:Rising b.path e.path 0 1 0 1)
 (lo:rise.v 0=0)(hi:rise.v 1=1)(W:Oriented P R):
 W.transport (G.trees e em)=W.transport (G.trees b bm):=by
 have ws:=arbitrary_rising_word rise (G.trees b bm) (G.trees e em) (by grind) (by grind) lo hi
 rw [←word_on_tree W,←word_on_tree W,ws]
#print axioms geometry_reverses
#print axioms geometry_reparam
end LQG.Kinematics.AnalyticMesh.AtlasGeom

