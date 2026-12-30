import LQG.Kinematics.AnalyticMeshManifoldPathIdentities
/-! A list of genuinely independent physical query arcs has independent
product Haar holonomies, even when a common chart introduces many extra
vertices. Construct an explicit no-reuse Haar-preserving circuit onto
the list of *arc* queries, not merely the basis cells of a chosen graph. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws HaarCircuit
open LQG.Kinematics.PetalOrientation (Spin)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {S:Space P}{es:List (Edge S R)}(G:Graph es)
abbrev QueryArc (es:List (Edge S R)):={e:Edge S R//e∈es}
def noShared (e b:QueryArc es):Prop:=∀s t,segment s→segment t→e.val.path s=b.val.path t→s=0∨s=1
def queryWord (p:QueryArc es):SignedWord (P→Prop):=(word (G.trees p.val p.property)).map Symbol.signedKey
theorem queryKeys (p:QueryArc es):keys (queryWord G p)=(leaves (G.trees p.val p.property)).map imageKey:=by
 simp [keys,queryWord,word,stamp,Symbol.signedKey,List.map_map,Function.comp_def]
theorem distinct_queries (u v:QueryArc es)(disj:noShared u v)(s:P→Prop):
 s∈keys (queryWord G u)→s∉keys (queryWord G v):=by
 rw [queryKeys,queryKeys];intro one two
 obtain ⟨a,_,e₁⟩:=List.mem_map.mp one;obtain ⟨b,_,e₂⟩:=List.mem_map.mp two
 obtain ⟨z,iz⟩:=midpoint_inside a.lo a.hi a.direction
 obtain ⟨y,iy,same⟩:=(converse_key a b (e₁.trans e₂.symm)).1 z (closed_of_open iz)
 have extreme:=disj z y (on_segment a (closed_of_open iz)) (on_segment b iy) same
 have l:=a.begin0;have h:=a.end1;have m:=iz.1;have n:=iz.2;grind
theorem legal_queries (ps:List (QueryArc es))(hi:ps.Pairwise noShared):legalWords (ps.map (queryWord G)):=by
 constructor
 · intro w h;obtain ⟨p,_,rfl⟩:=List.mem_map.mp h
   have ne:=nonempty_symbols (G.trees p.val p.property)
   simpa [queryWord] using ne
 · change (allKeys (List.map (queryWord G) ps)).Nodup
   induction ps with
   | nil=>simp [allKeys]
   | cons a ps ih=>
    obtain ⟨disj,tail⟩:=List.pairwise_cons.mp hi
    change ((keys (queryWord G a))++allKeys (ps.map (queryWord G))).Nodup
    apply List.pairwise_append.mpr;refine ⟨?_,ih tail,?_⟩
    · rw [queryKeys];exact distinct_tree_keys a.val.embedded (G.trees a.val a.property)
    · intro k mem j hit eq;subst j
      obtain ⟨w,member,kw⟩:=List.mem_flatMap.mp hit;obtain ⟨b,hb,rfl⟩:=List.mem_map.mp member
      exact distinct_queries G a b (disj b hb) k mem kw
theorem independent_arc_circuit (ps:List (QueryArc es))(hi:ps.Pairwise noShared):
 ∃c:Gate (width G) ps.length,∀x:Tuple (Spin R) (width G),run c x=pack (fun e:QueryArc es=>query G x e.val e.property) ps:=by
 have all:∀k∈allKeys (ps.map (queryWord G)),k∈(basisOf G).map Cell.key:=by
   intro k hk;obtain ⟨w,hit,mem⟩:=List.mem_flatMap.mp hk;obtain ⟨e,_,rfl⟩:=List.mem_map.mp hit
   rw [queryKeys] at mem;obtain ⟨a,_,rfl⟩:=List.mem_map.mp mem;exact represents G ⟨e.val,e.property,a⟩
 obtain ⟨c,spec⟩:=labelled_compile (R:=R) (basisOf G) Cell.key ps (queryWord G) (legal_queries G ps hi) all
 refine ⟨c,?_⟩;intro x;let A:=coordinates G x
 have step:=spec A
 change run c (vector G A)=_ at step;rw [vector_surjective] at step
 exact step.trans (pack_on ps _ _ (fun e _=>(actual_evaluation A _).trans (word_on_tree _ _)))
#print axioms independent_arc_circuit
end LQG.Kinematics.AnalyticMesh.AtlasGeom

