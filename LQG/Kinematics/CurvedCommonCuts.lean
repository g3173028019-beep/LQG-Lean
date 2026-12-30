import LQG.Kinematics.CurvedGraphHaar
/-! A finite marked partition for any finite batch of actual analytic arcs
and straight lines. Each requested arc is marked at both endpoints, all
coincident-carrier endpoints and all intersections with distinct smooth
carriers or queried straight lines. The successive marks are spatially
ordered and there is no unmarked crossing on an interior elementary arc. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved
open MeasureTheory PL Finset
attribute [local instance] Classical.decEq Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
abbrev Request:=AnalyticCurve × ℝ × ℝ
def region (q:Request):Set ℝ:=Set.uIcc q.2.1 q.2.2
theorem compact_region (q:Request):IsCompact (region q):=isCompact_uIcc
def lineCuts (q:Request) (e:Segment):Finset ℝ:=(analytic_mixed q.1 e.1 e.2 (compact_region q)).toFinset
def otherCuts (q r:Request):Finset ℝ:=
  if h:q.1=r.1 then {r.2.1,r.2.2} else (analytic_mutual q.1 r.1 h (compact_region q)).toFinset
def marksFor (J:Finset Segment) (C:Finset Request) (q:Request):Finset ℝ:=
  {q.2.1,q.2.2} ∪ (J.biUnion (lineCuts q) ∪ C.biUnion (otherCuts q))
def tracks (C:Finset Request):Finset AnalyticCurve:=C.image Prod.fst
def marks (J:Finset Segment) (C:Finset Request) (c:AnalyticCurve):Finset ℝ:=
  (C.filter (fun q=>q.1=c)).biUnion (marksFor J C)
theorem marks_cover {J:Finset Segment} {C:Finset Request} {q:Request} (hq:q∈C):
    marksFor J C q⊆marks J C q.1:=fun _ h=>mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,rfl⟩,h⟩
theorem both {J:Finset Segment} {C:Finset Request} {q:Request} (hq:q∈C):
    q.2.1∈marks J C q.1 ∧ q.2.2∈marks J C q.1:=by
  constructor <;> apply marks_cover hq <;> simp [marksFor]
theorem meets_line {J:Finset Segment} {C:Finset Request} {q:Request} (hq:q∈C) {e:Segment} (he:e∈J)
    {u:ℝ} (inRange:u∈region q) (hit:aSite q.1 u∈carrier e.1 e.2):u∈marks J C q.1:=
  marks_cover hq (mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨e,he,(by simpa only [lineCuts,Set.Finite.mem_toFinset,Set.mem_setOf_eq] using And.intro inRange hit)⟩)))
theorem meets_track {J:Finset Segment} {C:Finset Request} {q r:Request} (hq:q∈C) (hr:r∈C)
    (ne:q.1≠r.1) {u:ℝ} (inRange:u∈region q) (hit:aSite q.1 u∈Set.range (aSite r.1)):u∈marks J C q.1:=by
  apply marks_cover hq;apply mem_union_right;apply mem_union_right
  exact mem_biUnion.mpr ⟨r,hr,by simpa only [otherCuts,dif_neg ne,Set.Finite.mem_toFinset,Set.mem_setOf_eq] using And.intro inRange hit⟩
theorem marks_nonempty (J:Finset Segment) (C:Finset Request) (k:tracks C):(marks J C k.val).Nonempty:=by
  obtain ⟨q,hq,eq⟩:=mem_image.mp k.property
  rw [←eq];exact ⟨_,(both (J:=J) hq).1⟩
def num (J:Finset Segment) (C:Finset Request) (k:tracks C):ℕ:=(marks J C k.val).card-1
theorem mark_count (J:Finset Segment) (C:Finset Request) (k:tracks C):(marks J C k.val).card=num J C k+1:=by
  have :=card_pos.mpr (marks_nonempty J C k);unfold num;omega
def ordering (J:Finset Segment) (C:Finset Request) (k:tracks C):Fin (num J C k+1) ≃o (marks J C k.val):=
  (marks J C k.val).orderIsoOfFin (mark_count J C k)
def mesh (J:Finset Segment) (C:Finset Request):Mesh (tracks C) where
  c:=Function.Embedding.subtype _
  len:=num J C
  t k:=(marks J C k.val).orderEmbOfFin (mark_count J C k)
theorem no_hidden_mark (J:Finset Segment) (C:Finset Request) (c:tracks C)
    (i:Fin (num J C c)) {u:ℝ} (hl:(mesh J C).t c i.castSucc<u) (hr:u<(mesh J C).t c i.succ):
    u∉marks J C c.val:=by
  intro hit;let k:=(ordering J C c).symm ⟨u,hit⟩
  have eq:(mesh J C).t c k=u:=congrArg Subtype.val ((ordering J C c).apply_symm_apply ⟨u,hit⟩)
  rw [←eq] at hl hr
  have l:i.castSucc < k:=((mesh J C).t c).lt_iff_lt.mp hl
  have r:k < i.succ:=((mesh J C).t c).lt_iff_lt.mp hr
  change i.val < k.val at l;change k.val < i.val+1 at r;omega
#print axioms meets_line
#print axioms meets_track
#print axioms no_hidden_mark
end LQG.Kinematics.Graph.Curved
