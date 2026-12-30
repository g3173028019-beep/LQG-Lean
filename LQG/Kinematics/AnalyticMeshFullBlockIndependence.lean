import LQG.Kinematics.AnalyticMeshSignedCoarseBlocks
/-! The coarse independent coordinates of any *overlapping input path
family* become disjoint, nonempty blocks of actual finer physical keys.
This is the constructive finite-Haar legality certificate needed for
Kolmogorov consistency of their correlated holonomy queries. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem separated_descendants {f g:R→V R}{m M:List (V R)}(a:Atom f m)(b:Atom g m)(s:Atom f M)(t:Atom g M)
 (ends:jointEnds a b)(S:Subarc s a.lo a.hi)(T:Subarc t b.lo b.hi):imageKey s≠imageKey t:=by
 intro id;obtain ⟨x,hx⟩:=midpoint_inside s.lo s.hi s.direction
 have ex:closedRange s.lo s.hi x:=closed_of_open hx
 have well:=(carrier_iff_key s t).2 id;obtain ⟨y,hy,e⟩:=well.1 x ex
 have oldX:=restrict_range S.lower S.upper x ex;have oldY:=restrict_range T.lower T.upper y hy
 have on:=(ends x y oldX oldY e).1;have l:=S.lower;have u:=S.upper;obtain ⟨left,right⟩:=hx
 rcases on with p|q <;> grind
theorem independent_blocks {ps:List (Input R)}{D:Chart ps}{M:List (V R)}(inc:∀x∈D.m,x∈M)
 (p q:Occurrence D)(different:p.key≠q.key)(k:V R→Prop)(s:k∈(projectedWord inc p).map Prod.fst):
 k∉(projectedWord inc q).map Prod.fst:=by
 intro t;obtain ⟨c,hc,eqC⟩:=(word_key_mem inc p k).1 s
 obtain ⟨d,hd,eqD⟩:=(word_key_mem inc q k).1 t
 rcases D.overlaps p.path p.included q.path q.included p.atom q.atom with overlap|separate
 · exact different (same_key p.atom q.atom overlap)
 · have C:=bounds_tree (canonTree inc p.carrier) c hc;have U:=bounds_tree (canonTree inc q.carrier) d hd
   exact separated_descendants p.atom q.atom c d separate ⟨C.1,C.2⟩ ⟨U.1,U.2⟩ (eqC.trans eqD.symm)
def legalWords {K:Type}(ws:List (SignedWord K)):Prop:=
 (∀w∈ws,w≠[]) ∧ ((ws.flatMap (fun w=>w.map Prod.fst)).Nodup)
theorem blocks_legal {ps:List (Input R)}(D:Chart ps){M:List (V R)}(inc:∀x∈D.m,x∈M):
 legalWords ((basis D).map (projectedWord inc)):=by
 have all (xs:List (Occurrence D))(nod:(xs.map Occurrence.key).Nodup):
    (xs.flatMap (fun o=>(projectedWord inc o).map Prod.fst)).Nodup:=by
   induction xs with
   | nil=>simp
   | cons p xs ih=>
     obtain ⟨away,others⟩:=List.nodup_cons.mp nod
     rw [List.flatMap_cons,List.nodup_append]
     refine ⟨(word_keys_once inc p).1,ih others,?_⟩;intro k kh r rh eq;subst r
     obtain ⟨q,qm,rq⟩:=List.mem_flatMap.mp rh
     exact independent_blocks inc p q (fun id=>away (List.mem_map.mpr ⟨q,qm,id.symm⟩)) k kh rq
 refine ⟨?_,?_⟩
 · intro w hw;obtain ⟨o,_,rfl⟩:=List.mem_map.mp hw;exact (word_keys_once inc o).2
 · simpa [List.flatMap_map,Function.comp_def] using all (basis D) (basis_distinct D)
theorem inside_finer_chart {ps qs:List (Input R)}(D:Chart ps)(U:Chart qs)(subset:∀p∈ps,p∈qs)(inc:∀x∈D.m,x∈U.m)
 (o:Occurrence D)(k:V R→Prop)(h:k∈(projectedWord inc o).map Prod.fst):k∈(basis U).map Occurrence.key:=by
 obtain ⟨a,_,rfl⟩:=(word_key_mem inc o k).1 h;exact basis_complete U o.path (subset _ o.included) a
#print axioms blocks_legal
#print axioms inside_finer_chart
end LQG.Kinematics.AnalyticMesh
