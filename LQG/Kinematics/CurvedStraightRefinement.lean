import LQG.Kinematics.CurvedCommonCuts
/-! A single embedded finite refinement, not just an independence
calculation. All actual mixed crossings appear on *both* incident
carriers. If two straight supporting lines are distinct their intersection
is at most one point. Extra cut points outside the original straight
intervals are harmless: requested paths use only the cells between their
own endpoint indices. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved
open PL Finset AffineSubspace
attribute [local instance] Classical.decEq Classical.propDecidable
theorem line_inter {a b:Segment} (h:carrier a.1 a.2≠carrier b.1 b.2):
    ((carrier a.1 a.2:Set Point) ∩ (carrier b.1 b.2:Set Point)).Subsingleton:=by
  rintro x ⟨xa,xb⟩ y ⟨ya,yb⟩
  by_contra ne
  exact h ((carrier_selected rfl xa ya ne).symm.trans (carrier_selected rfl xb yb ne))
def crosses (a b:Segment):Finset Point:=
  if h:carrier a.1 a.2=carrier b.1 b.2 then ∅ else (line_inter h).finite.toFinset
def oldMarks (J:Finset Segment) (C:Finset Request) (e:Segment):Finset Point:=
  {e.1,e.2} ∪ ((C.biUnion fun q=>(lineCuts q e).image (aSite q.1)) ∪ J.biUnion (crosses e))
def enriched (J:Finset Segment) (C:Finset Request):Finset Segment:=
  J ∪ J.biUnion (fun e=>(oldMarks J C e).image (fun p=>(e.1,p)))
theorem rich_mem {J:Finset Segment} {C:Finset Request} {e:Segment} (h:e∈J):e∈enriched J C:=mem_union_left _ h
theorem marked_vertex {J:Finset Segment} {C:Finset Request} {e:Segment} (he:e∈J) {x:Point}
    (onLine:x∈carrier e.1 e.2) (mark:x∈oldMarks J C e):
    x∈vertices (enriched J C) (carrier e.1 e.2):=by
  by_cases eq:e.1=x
  · rw [←eq];exact (end_mem (enriched J C) (⟨e,rich_mem he⟩:enriched J C)).1
  have sub:(e.1,x)∈enriched J C:=mem_union_right _ (mem_biUnion.mpr ⟨e,he,mem_image.mpr ⟨x,mark,rfl⟩⟩)
  have same:carrier e.1 x=carrier e.1 e.2:=carrier_selected rfl (left_mem_affineSpan_pair ..) onLine eq
  exact mem_biUnion.mpr ⟨(e.1,x),mem_filter.mpr ⟨sub,same⟩,by simp⟩
theorem shared_mixed_vertex {J:Finset Segment} {C:Finset Request} {q:Request} {e:Segment} (hq:q∈C) (he:e∈J) {u:ℝ}
    (reg:u∈region q) (hit:aSite q.1 u∈carrier e.1 e.2):
    u∈marks J C q.1 ∧ aSite q.1 u∈vertices (enriched J C) (carrier e.1 e.2):=by
  refine ⟨meets_line hq he reg hit,marked_vertex he hit ?_⟩
  apply mem_union_right;apply mem_union_left;apply mem_biUnion.mpr
  refine ⟨q,hq,mem_image.mpr ⟨u,?_,rfl⟩⟩
  simpa only [lineCuts,Set.Finite.mem_toFinset,Set.mem_setOf_eq] using And.intro reg hit
theorem shared_line_vertex {J:Finset Segment} {C:Finset Request} {a b:Segment} (ha:a∈J) (hb:b∈J)
    (diff:carrier a.1 a.2≠carrier b.1 b.2) {x:Point} (xa:x∈carrier a.1 a.2) (xb:x∈carrier b.1 b.2):
    x∈vertices (enriched J C) (carrier a.1 a.2) ∧ x∈vertices (enriched J C) (carrier b.1 b.2):=by
  have side {e f:Segment} (hf:f∈J) (ne:carrier e.1 e.2≠carrier f.1 f.2)
      (xe:x∈carrier e.1 e.2) (xf:x∈carrier f.1 f.2):x∈oldMarks J C e:=by
    apply mem_union_right;apply mem_union_right;apply mem_biUnion.mpr
    exact ⟨f,hf,by simp only [crosses,dif_neg ne,Set.Finite.mem_toFinset,Set.mem_inter_iff];exact ⟨xe,xf⟩⟩
  exact ⟨marked_vertex ha xa (side hb diff xa xb),marked_vertex hb xb (side ha diff.symm xb xa)⟩
theorem crossing_ranks {J:Finset Segment} {C:Finset Request} {q:Request} {e:Segment} (hq:q∈C) (he:e∈J) {u:ℝ}
    (reg:u∈region q) (hit:aSite q.1 u∈carrier e.1 e.2):
    let L:=key (enriched J C) ⟨e,rich_mem he⟩
    let k:tracks C:=⟨q.1,mem_image.mpr ⟨q,hq,rfl⟩⟩
    ∃(i:Fin (length (enriched J C) L+1)) (j:Fin (num J C k+1)),
      ((canonicalGrid (enriched J C)).site L i)=aSite k.val ((mesh J C).t k j) ∧ (mesh J C).t k j=u:=by
  dsimp only
  let L:=key (enriched J C) ⟨e,rich_mem he⟩
  let k:tracks C:=⟨q.1,mem_image.mpr ⟨q,hq,rfl⟩⟩
  obtain ⟨hu,hp⟩:=shared_mixed_vertex hq he reg hit
  let i:=(points (enriched J C) L).symm ⟨aSite q.1 u,hp⟩
  let j:=(ordering J C k).symm ⟨u,hu⟩
  have iEq:(canonicalGrid (enriched J C)).site L i=aSite q.1 u:=congrArg Subtype.val ((points _ _).apply_symm_apply _)
  have jEq:(mesh J C).t k j=u:=congrArg Subtype.val ((ordering J C k).apply_symm_apply _)
  exact ⟨i,j,(by rw [jEq];exact iEq),jEq⟩
#print axioms shared_line_vertex
#print axioms crossing_ranks
end LQG.Kinematics.Graph.Curved
