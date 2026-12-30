import LQG.Kinematics.AnalyticMeshManifoldFiniteProjection
/-! Each *actual* manifold coarse link is a nonempty signed word of
disjoint fine independent link supports. Two distinct paths with
coinciding endpoints need not be the same physical variable. -/
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es:List (Edge S R)}{D:Graph es}{M:List P}
theorem nonempty_symbols {f:R→P}{m:List P}{l h:R}(T:Tree f m l h):word T≠[]:=by
 have lt:=ordered_tree T
 obtain ⟨x,inside⟩:=midpoint_inside l h lt;obtain ⟨c,mem,_⟩:=covers T x (closed_of_open inside)
 exact fun e=>List.not_mem_nil (a:=stamp c) (e ▸ (show stamp c∈word T from List.mem_map.mpr ⟨c,mem,rfl⟩))
theorem physical_word_keys (inc:∀x∈D.marks,x∈M)(o:Cell D):
 (coordinateWord inc o).map Prod.fst=
 if o.orientation then (leaves (o.tree inc)).map imageKey else ((leaves (o.tree inc)).map imageKey).reverse:=by
 cases h:o.orientation <;> simp [coordinateWord,normWord,normalized,h,oppositeWord,Symbol.signedKey,Symbol.rev,word,stamp,List.map_map,Function.comp_def]
theorem physical_word_support (inc:∀x∈D.marks,x∈M)(o:Cell D)(k:P→Prop):
 k∈(coordinateWord inc o).map Prod.fst ↔ ∃a∈leaves (o.tree inc),imageKey a=k:=by
 rw [physical_word_keys];cases o.orientation <;> simp [List.mem_map]
theorem physical_keys_once (inc:∀x∈D.marks,x∈M)(o:Cell D):
 (coordinateWord inc o)≠[] ∧ ((coordinateWord inc o).map Prod.fst).Nodup:=by
 have nod:=distinct_tree_keys o.edge.embedded (o.tree inc)
 have keys:=physical_word_keys inc o
 constructor
 · intro z;have v:=nonempty_symbols (o.tree inc)
   cases bare:o.orientation <;> simp [coordinateWord,normWord,normalized,bare,oppositeWord] at z <;> exact v z
 · rw [keys];cases o.orientation <;> simp;exact (List.reverse_perm _).symm.nodup nod;exact nod
theorem key_collision {f g:R→P}{m:List P}(a:Atom f m)(b:Atom g m)(e:Atom f M)(k:Atom g M)
 (ends:jointEnds a b)(sub:Subarc e a.lo a.hi)(other:Subarc k b.lo b.hi):imageKey e≠imageKey k:=by
 intro eq;obtain ⟨u,inside⟩:=midpoint_inside e.lo e.hi e.direction
 have closed:=closed_of_open inside
 obtain ⟨v,j,id⟩:=(converse_key e k eq).1 u closed
 have endsU:=(ends u v (restrict_range sub.lower sub.upper u closed) (restrict_range other.lower other.upper v j) id).1
 have l:=inside.1;have h:=inside.2;have low:=sub.lower;have hi:=sub.upper;grind
theorem disjoint_physical (inc:∀x∈D.marks,x∈M)(a b:Cell D)(ne:a.key≠b.key)(k:P→Prop):
 k∈(coordinateWord inc a).map Prod.fst→k∉(coordinateWord inc b).map Prod.fst:=by
 intro la rb;obtain ⟨e,mem,ek⟩:=(physical_word_support inc a k).1 la
 obtain ⟨f,nem,fk⟩:=(physical_word_support inc b k).1 rb
 have ends:jointEnds a.atom b.atom:=(D.geometric a.edge a.present b.edge b.present a.atom b.atom).resolve_left
   (fun same=>ne (same_key a.atom b.atom same))
 obtain ⟨lo,hi⟩:=bounds_tree _ e mem;obtain ⟨low,high⟩:=bounds_tree _ f nem
 exact key_collision a.atom b.atom e f ends ⟨lo,hi⟩ ⟨low,high⟩ (ek.trans fk.symm)
theorem physical_legal (D:Graph es){N:List P}(inc:∀x∈D.marks,x∈N):legalWords ((basisOf D).map (coordinateWord inc)):=by
 have H (os:List (Cell D))(nod:(os.map Cell.key).Nodup):(os.flatMap (fun o=>(coordinateWord inc o).map Prod.fst)).Nodup:=by
   induction os with
   | nil=>simp
   | cons a es ih=>
     obtain ⟨skip,rest⟩:=List.nodup_cons.mp nod
     apply List.pairwise_append.mpr;refine ⟨(physical_keys_once inc a).2,ih rest,?_⟩
     intro k occurs j hit eq;subst j;obtain ⟨b,mem,known⟩:=List.mem_flatMap.mp hit
     exact disjoint_physical inc a b (fun dup=>skip (List.mem_map.mpr ⟨b,mem,dup.symm⟩)) k occurs known
 constructor
 · intro w h;obtain ⟨c,_,rfl⟩:=List.mem_map.mp h;exact (physical_keys_once inc c).1
 · simpa [List.flatMap_map,Function.comp_def] using H (basisOf D) (distinguished D)
#print axioms physical_legal
end LQG.Kinematics.AnalyticMesh.AtlasGeom
