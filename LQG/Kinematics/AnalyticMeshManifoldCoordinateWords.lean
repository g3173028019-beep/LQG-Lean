import LQG.Kinematics.AnalyticMeshManifoldWordReversal
import LQG.Kinematics.AnalyticMeshHaarGateCompiler
/-! Coarse and fine color coordinates for a manifold graph. Choose a
representative of *each closed support*, normalize its sign using its
unordered pair of real ends, and prove that its complete fine word
is unchanged even if a reversed representative is chosen instead. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es:List (Edge S R)}
structure Cell (D:Graph es) where
 edge:Edge S R
 present:edge∈es
 atom:Atom edge.path D.marks
def Cell.key {D:Graph es}(c:Cell D):P→Prop:=imageKey c.atom
def Cell.orientation {D:Graph es}(c:Cell D):Bool:=along (c.edge.path c.atom.lo) (c.edge.path c.atom.hi)
def cells (D:Graph es):List (Cell D):=es.attach.flatMap (fun e=>(leaves (D.trees e.val e.property)).map (fun a=>⟨e.val,e.property,a⟩))
def basisOf (D:Graph es):List (Cell D):=reps Cell.key (cells D)
theorem distinguished (D:Graph es):((basisOf D).map Cell.key).Nodup:=(reps_keys _ _).1
theorem represents (D:Graph es)(c:Cell D):c.key∈(basisOf D).map Cell.key:=by
 apply ((reps_keys _ _).2 _).2;apply List.mem_map.mpr;refine ⟨c,?_,rfl⟩
 obtain ⟨e,mem,a⟩:=c;apply List.mem_flatMap.mpr;refine ⟨⟨e,mem⟩,List.mem_attach ..,?_⟩
 obtain ⟨x,hx⟩:=midpoint_inside a.lo a.hi a.direction
 obtain ⟨c,cm,ch⟩:=covers (D.trees e mem) x (on_segment a (closed_of_open hx))
 exact List.mem_map.mpr ⟨a,(same_atom a c hx ch).symm ▸ cm,rfl⟩
def normalized (b:Bool)(w:List (Symbol P)):List (Symbol P):=if b then w else oppositeWord w
theorem normalization_flip (b:Bool)(w:List (Symbol P)):normalized (!b) (oppositeWord w)=normalized b w:=by
 cases b <;> simp [normalized,opposite_twice]
def Cell.tree {D:Graph es}{M:List P}(c:Cell D)(inc:∀x∈D.marks,x∈M):Tree c.edge.path M c.atom.lo c.atom.hi:=
 Classical.choice (refine_atom c.atom c.edge.embedded inc)
def normWord {D:Graph es}{M:List P}(inc:∀x∈D.marks,x∈M)(c:Cell D):List (Symbol P):=normalized c.orientation (word (c.tree inc))
theorem support_word (complete:orderComplete R){D:Graph es}{M:List P}(inc:∀x∈D.marks,x∈M)(a b:Cell D)(eq:a.key=b.key):
 normWord inc a=normWord inc b:=by
 have words:=oriented_words complete a.atom b.atom (converse_key a.atom b.atom eq) (topological_apart S a.edge.continuous b.edge.continuous)
   a.edge.embedded b.edge.embedded (a.tree inc) (b.tree inc)
 rcases words with ⟨l,h,w⟩|⟨l,h,w⟩
 · have same:a.orientation=b.orientation:=by dsimp [Cell.orientation];rw [l,h]
   dsimp only [normWord];rw [same,w]
 · have rev:b.orientation= !a.orientation:=by
     dsimp [Cell.orientation];rw [←l,←h];exact along_flip (separated_ends a.atom a.edge.embedded)
   dsimp only [normWord];rw [rev,w,normalization_flip]
def Symbol.signedKey (s:Symbol P):(P→Prop)×Bool:=(s.support,along s.entry s.out)
def coordinateWord {D:Graph es}{M:List P}(inc:∀x∈D.marks,x∈M)(a:Cell D):SignedWord (P→Prop):=(normWord inc a).map Symbol.signedKey
theorem coordinate_same (complete:orderComplete R){D:Graph es}{M:List P}(inc:∀x∈D.marks,x∈M)(a b:Cell D)(eq:a.key=b.key):
 coordinateWord inc a=coordinateWord inc b:=congrArg (List.map Symbol.signedKey) (support_word complete inc a b eq)
#print axioms represents
#print axioms coordinate_same
end LQG.Kinematics.AnalyticMesh.AtlasGeom
