import LQG.Kinematics.GeometricImageCellOrder
/-! Every ambient image of a cofinal graph is still a genuinely embedded
network after cutting into nondegenerate target-chart arcs. Haar
independence therefore follows from the already proved conditional
SU(2) law, not from membership of a proposed AL symmetry group. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
open PL Set Filter MeasureTheory GermDiff
set_option backward.isDefEq.respectTransparency false
def Split (e f:Piece):Prop:=(∀q,Inside e q→point e.c q∉locus f) ∧ (∀q,Inside f q→point f.c q∉locus e)
variable {F:Point≃ₜPoint} {c:Track}
theorem before {u v:Cell F c} (order:u.hi≤v.lo):Split u.dest v.dest:=by
  constructor
  · intro q h inV;obtain ⟨s,ss,es⟩:=u.interior h;obtain ⟨t,tt,et⟩:=v.origin inV
    have eq:s=t:=(point_inj c) (F.injective (es.trans et.symm));exact ((ss.2.trans_le (order.trans tt.1))).ne eq
  · intro q h inU;obtain ⟨s,ss,es⟩:=v.interior h;obtain ⟨t,tt,et⟩:=u.origin inU
    have eq:t=s:=(point_inj c) (F.injective (et.trans es.symm));exact (((tt.2.trans order).trans_lt ss.1)).ne eq
theorem strong_pairs {a b:ℝ} (p:OrderedPath F c a b):(pieces p).Pairwise Split:=
  List.pairwise_map.mpr ((ordered p).imp (fun h=>before h))
theorem proper {a b:ℝ} (p:OrderedPath F c a b):Separated (pieces p):=by
  refine ⟨?_,?_⟩
  · intro e he;obtain ⟨v,hv,eq⟩:=List.mem_map.mp he;subst e;exact v.nonzero
  · intro l e r eq q inside;have split:=strong_pairs p;rw [eq] at split
    have lr:=List.pairwise_append.mp split;have er:=List.pairwise_cons.mp lr.2.1
    constructor
    · rintro ⟨f,hf,t,ht,et⟩;exact (lr.2.2 f hf e (List.mem_cons_self ..)).2 q inside ⟨t,ht,et⟩
    · rintro ⟨f,hf,t,ht,et⟩;exact (er.1 f hf).1 q inside ⟨t,ht,et⟩
theorem point_source {a b:ℝ} (p:OrderedPath F c a b) {x:Point} (seen:x∈trace (pieces p)):
    ∃t∈Icc a b,F (point c t)=x:=by
  obtain ⟨e,he,q,hq,eq⟩:=seen;obtain ⟨v,hv,rfl⟩:=List.mem_map.mp he
  obtain ⟨t,ht,m⟩:=v.origin ⟨q,hq,eq⟩;have r:=region p hv;exact ⟨t,⟨r.1.trans ht.1,ht.2.trans r.2⟩,m⟩
theorem interior_source {a b:ℝ} (p:OrderedPath F c a b) {e:Piece} (he:e∈pieces p) {q:ℝ} (h:Inside e q):
    ∃t∈Ioo a b,F (point c t)=point e.c q:=by
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp he;obtain ⟨t,ht,eq⟩:=v.interior h
  have r:=region p hv;exact ⟨t,⟨r.1.trans_lt ht.1,ht.2.trans_le r.2⟩,eq⟩
def HasGerms (F:Point≃ₜPoint):Prop:=∀c r s,∃d,∀ᶠq in germ s r,On F c d q
def meshRoute (M:Mesh.Grid) (F:Point≃ₜPoint) (h:HasGerms F) (i:M.Atom):OrderedPath F (M.piece i).c (M.piece i).s (M.piece i).t:=
  (ordered_subdivision F _ (h _) _ _ (M.forward i).le).some
def graphImage (M:Mesh.Grid) (F:Point≃ₜPoint) (h:HasGerms F) (i:M.Atom):List Piece:=pieces (meshRoute M F h i)
theorem image_embedded (M:Mesh.Grid) (F:Point≃ₜPoint) (h:HasGerms F):Network.Embedded (graphImage M F h):=by
  refine ⟨fun i=>proper _,?_⟩;intro i a e b eq q intr j ne away
  have he:e∈graphImage M F h i:=eq ▸ List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨t,ht,here⟩:=interior_source (meshRoute M F h i) he intr
  obtain ⟨s,hs,there⟩:=point_source (meshRoute M F h j) away
  exact ne (M.unique_interior i j (.inl ht) ⟨s,mem_uIcc_of_le hs.1 hs.2,F.injective (there.trans here.symm)⟩).symm
theorem image_nonempty (M:Mesh.Grid) (F:Point≃ₜPoint) (h:HasGerms F) (i:M.Atom):graphImage M F h i≠[]:=by
  intro empty;have e:cells (meshRoute M F h i)=[]:=List.map_eq_nil_iff.mp empty
  exact (M.forward i).ne (empty_only _ e)
theorem image_law (M:Mesh.Grid) (F:Point≃ₜPoint) (h:HasGerms F):
    MeasurePreserving (Network.read (graphImage M F h)) Pin.NZLaw (graphHaar M.Atom):=
  Network.independent_haar _ (image_embedded M F h) (image_nonempty M F h)
#print axioms image_embedded
#print axioms image_law
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
