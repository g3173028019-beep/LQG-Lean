import LQG.Kinematics.AnalyticMeshManifoldCoordinateWords
/-! Project an arbitrary fine manifold holonomy assignment back to real
coarse supports, for any independent orientation conventions. Both
subdivision and the choice of a reversed support representative drop out. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
variable {S:Space P}{es:List (Edge S R)}
def symValue (W:Oriented P R)(s:Symbol P):Spin R:=W.read s.support s.entry s.out
def wordValue (W:Oriented P R)(w:List (Symbol P)):Spin R:=foldWord (symValue W) w
theorem word_on_tree (W:Oriented P R){f:R→P}{m:List P}{l h:R}(T:Tree f m l h):wordValue W (word T)=W.transport T:=by
 unfold Oriented.transport wordValue word
 induction leaves T with
 | nil=>rfl
 | cons a xs ih=>change W.onAtom a*foldWord (symValue W) (xs.map stamp)=W.onAtom a*foldWord W.onAtom xs;rw [ih]
theorem actual_evaluation (A:(P→Prop)→Spin R)(w:List (Symbol P)):evalWord A (w.map Symbol.signedKey)=wordValue (fromBank A) w:=by
 induction w with
 | nil=>rfl
 | cons i is ih=>change symValue (fromBank A) i*evalWord A (is.map Symbol.signedKey)=symValue (fromBank A) i*wordValue (fromBank A) is;rw [ih]
theorem evaluate_reversed (W:Oriented P R)(w:List (Symbol P))(valid:∀s∈w,s.entry≠s.out):wordValue W (oppositeWord w)=(wordValue W w)⁻¹:=by
 induction w with
 | nil=>exact inv_unit.symm
 | cons s ss ih=>
   have rest:=ih (fun x m=>valid x (List.mem_cons_of_mem _ m))
   have raw:oppositeWord (s::ss)=oppositeWord ss++[s.rev]:=by simp [oppositeWord]
   have inv:symValue W s.rev=(symValue W s)⁻¹:=W.opposite s.support s.entry s.out (valid s List.mem_cons_self)
   rw [raw];change foldWord (symValue W) (oppositeWord ss++[s.rev])=_
   rw [fold_join];change wordValue W (oppositeWord ss)*(symValue W s.rev*1)=(symValue W s*wordValue W ss)⁻¹
   rw [rest,unitR,inv,inv_mul]
theorem proper_word {f:R→P}{m:List P}{l h:R}(T:Tree f m l h)(inj:embedding f):∀s∈word T,s.entry≠s.out:=by
 intro s h;obtain ⟨e,_,rfl⟩:=List.mem_map.mp h;exact separated_ends e inj
def projection (D:Graph es){M:List P}(inc:∀x∈D.marks,x∈M)(A:(P→Prop)→Spin R)(k:P→Prop):Spin R:=
 if h:∃c:Cell D,c.key=k then evalWord A (coordinateWord inc (Classical.choose h)) else 1
theorem projection_key (complete:orderComplete R){D:Graph es}{M:List P}(inc:∀x∈D.marks,x∈M)(A:(P→Prop)→Spin R)(c:Cell D):
 projection D inc A c.key=evalWord A (coordinateWord inc c):=by
 have hit:∃e:Cell D,e.key=c.key:=⟨c,rfl⟩
 dsimp only [projection];rw [dif_pos hit];exact congrArg (evalWord A) (coordinate_same complete inc _ c (Classical.choose_spec hit))
theorem chosen_oriented_value (complete:orderComplete R){D:Graph es}{M:List P}(inc:∀x∈D.marks,x∈M)(A:(P→Prop)→Spin R)(c:Cell D)
 (T:Tree c.edge.path M c.atom.lo c.atom.hi):
 (fromBank (projection D inc A)).onAtom c.atom=(fromBank A).transport T:=by
 change signed c.orientation (projection D inc A c.key)=_;rw [projection_key complete inc A c]
 have value:=actual_evaluation A (normWord inc c)
 change evalWord A (coordinateWord inc c)=_ at value;rw [value]
 have order:word (c.tree inc)=word T:=congrArg (List.map stamp) (unique_leaves _ _)
 cases o:c.orientation
 · simp only [signed,normWord,o,normalized,Bool.false_eq_true,if_false,order,evaluate_reversed (fromBank A) (word T) (proper_word T c.edge.embedded),inv_inv]
   exact word_on_tree _ _
 · simp only [signed,normWord,o,normalized,if_true,order]
   exact word_on_tree _ _
#print axioms chosen_oriented_value
end LQG.Kinematics.AnalyticMesh.AtlasGeom
