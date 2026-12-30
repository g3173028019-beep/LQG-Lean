import LQG.Kinematics.GeometricImageCellOrder
/-! Path independence of the nonabelian SU(2) product across moving
seams. Two unrelated ordered coverings of the image of an interval give
identical transport, for every generalized connection, including highly
discontinuous ones; agreement is not postulated as part of a lift. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
open PL Set Filter GermDiff
open scoped Topology
set_option backward.isDefEq.respectTransparency false
variable {F:Point≃ₜPoint} {c:Track}
def value {a b:ℝ} (p:OrderedPath F c a b) (z:Pin.Seed):SU2:=word (pieces p) z
theorem reflexive (a:ℝ) (z:Pin.Seed):value (F:=F) (c:=c) (.refl a) z=1:=rfl
theorem glued {a b m:ℝ} (p:OrderedPath F c a m) (q:OrderedPath F c m b) (z:Pin.Seed):value (.glue p q) z=value p z*value q z:=by
  unfold value pieces;simp only [cells,List.map_append,word_append]
theorem single_chart {a b:ℝ} (p:OrderedPath F c a b) (d:Track) (lies:∀t∈Icc a b,On F c d t) (z:Pin.Seed):
    value p z=rel z d (par F c d a) (par F c d b):=by
  induction p with
  | refl r=>simp [value,pieces,cells,word,rel]
  | @single k a b dir source=>
    have window:Icc a b∈germ .right a:=inter_mem (show Ici a∈germ .right a from self_mem_nhdsWithin) (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds dir))
    have eq:k=d:=shared_germ F (c:=c) (t:=a) (s:=.right) (Filter.mem_of_superset window (fun _ hr=>lies _ hr)) (Filter.mem_of_superset window (fun _ hr=>source _ hr))
    subst k;simp [value,pieces,cells,Cell.dest,word,hol]
  | glue l r hl hr=>
    rw [glued,hl (fun t ht=>lies t ⟨ht.1,ht.2.trans r.dir⟩),hr (fun t ht=>lies t ⟨l.dir.trans ht.1,ht.2⟩)];unfold rel;group
theorem split_at {a b:ℝ} (p:OrderedPath F c a b) {s:ℝ} (hs:s∈Icc a b):
    ∃(l:OrderedPath F c a s) (r:OrderedPath F c s b),∀z,value p z=value l z*value r z:=by
  induction p generalizing s with
  | refl r=>have eq:s=r:=le_antisymm hs.2 hs.1;subst s;exact ⟨.refl r,.refl r,by simp [reflexive]⟩
  | @single d a b dir onTrack=>
    have l:∀t∈Icc a s,On F c d t:=fun t h=>onTrack t ⟨h.1,h.2.trans hs.2⟩
    have r:∀t∈Icc s b,On F c d t:=fun t h=>onTrack t ⟨hs.1.trans h.1,h.2⟩
    obtain ⟨L⟩:=go_cell hs.1 (fun t h=>l t (uIcc_of_le hs.1 ▸ h))
    obtain ⟨R⟩:=go_cell hs.2 (fun t h=>r t (uIcc_of_le hs.2 ▸ h))
    exact ⟨L,R,fun z=>by rw [single_chart _ d onTrack,single_chart L d l,single_chart R d r];unfold rel;group⟩
  | @glue a m b l r hl hr=>
    by_cases h:s ≤ m
    · obtain ⟨A,B,eq⟩:=hl ⟨hs.1,h⟩
      exact ⟨A,B.glue r,fun z=>by rw [glued,eq,glued,mul_assoc]⟩
    · obtain ⟨A,B,eq⟩:=hr ⟨le_of_not_ge h,hs.2⟩
      exact ⟨l.glue A,B,fun z=>by rw [glued,eq,glued,mul_assoc]⟩
theorem no_length {a b:ℝ} (p:OrderedPath F c a b) (e:a=b) (z:Pin.Seed):value p z=1:=by
  induction p with
  | refl=>rfl
  | single d dir _=>exact (dir.ne e).elim
  | @glue a m b l r hl hr=>
    have k:a=m:=le_antisymm l.dir (r.dir.trans_eq e.symm);rw [glued,hl k,hr (k.symm.trans e),mul_one]
theorem well_defined {a b:ℝ} (p q:OrderedPath F c a b) (z:Pin.Seed):value p z=value q z:=by
  induction p with
  | refl=>exact (no_length q rfl z).symm
  | single d h im=>exact (single_chart _ _ im z).trans (single_chart q _ im z).symm
  | @glue a m b l r hl hr=>
    obtain ⟨L,R,eq⟩:=split_at q ⟨l.dir,r.dir⟩
    rw [glued,eq,hl L,hr R]
#print axioms split_at
#print axioms well_defined
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
