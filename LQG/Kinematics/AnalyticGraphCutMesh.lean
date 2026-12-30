import LQG.Kinematics.IntertwinerTraceSeparation
/-! A *single* finite cut mesh across every queried carrier of the mixed
analytic spatial atlas. Distinct analytic carriers have finitely many
intersections on the entire compact parameter window. Mark all such
crossings on both incident carriers, not just the endpoint-of-path cuts. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Mesh
open PL Set Filter GermDiff
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq Classical.propDecidable
def box (R:ℝ):Set ℝ:=Icc (-R) R
theorem meetings {c d:Track} (ne:c≠d) (R:ℝ):Set.Finite {t|t∈box R ∧ point c t∈support d}:=by
  have neq:∃j:Fin 3,(fun t=>point d (coord d (point c t)) j)≠(fun t=>point c t j):=by
    by_contra! all;apply ne;apply Eq.symm;apply includes;intro t;funext j;exact congrFun (all j) t
  obtain ⟨j,hj⟩:=neq
  have an:AnalyticOnNhd ℝ (fun t=>point d (coord d (point c t)) j) univ:=(analytic_coord d j).comp (analytic_param c d) (mapsTo_univ _ _)
  apply (analytic_coincidences an (analytic_coord c j) hj (K:=box R) isCompact_Icc).subset
  rintro t ⟨ht,s,eq⟩;exact ⟨ht,congrFun (show point d (coord d (point c t))=point c t by rw [←eq,coord_point]) j⟩
def crosses (R:ℝ) (c d:Track):Finset ℝ:=if h:c=d then ∅ else (meetings h R).toFinset
def marks (C:Finset Track) (P:Finset ℝ) (R:ℝ) (c:Track):Finset ℝ:=
  insert 0 ((P.filter (·∈box R))∪C.biUnion (crosses R c))
theorem hit {C:Finset Track} {P:Finset ℝ} {R t:ℝ} {c d:Track} (different:c≠d) (hd:d∈C)
    (time:t∈box R) (meets:point c t∈support d):t∈marks C P R c:=by
  apply Finset.mem_insert_of_mem;apply Finset.mem_union_right;apply Finset.mem_biUnion.mpr
  exact ⟨d,hd,by simpa only [crosses,dif_neg different,Set.Finite.mem_toFinset,mem_setOf_eq] using And.intro time meets⟩
theorem bounded {C:Finset Track} {P:Finset ℝ} {R t:ℝ} {c:Track} (pos:0≤R) (m:t∈marks C P R c):t∈box R:=by
  rcases Finset.mem_insert.mp m with rfl|m
  · exact ⟨neg_nonpos.mpr pos,pos⟩
  rcases Finset.mem_union.mp m with l|r
  · exact (Finset.mem_filter.mp l).2
  obtain ⟨d,_,hd⟩:=Finset.mem_biUnion.mp r
  by_cases e:c=d
  · simp [crosses,e] at hd
  · have h:t∈box R ∧ point c t∈support d:=by simpa only [crosses,dif_neg e,Set.Finite.mem_toFinset,mem_setOf_eq] using hd
    exact h.1
structure Grid where
  tracks:Finset Track
  times:Finset ℝ
  R:ℝ
  nonneg:0≤R
namespace Grid
variable (M:Grid)
abbrev marksAt (c:M.tracks):=marks M.tracks M.times M.R c.val
def next (c:M.tracks):ℕ:=(M.marksAt c).card-1
theorem card (c:M.tracks):(M.marksAt c).card=M.next c+1:=by
  have h:(M.marksAt c).Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
  have n:=Finset.card_pos.mpr h;unfold next;omega
def order (c:M.tracks):Fin (M.next c+1) ≃o M.marksAt c:=(M.marksAt c).orderIsoOfFin (M.card c)
def t (c:M.tracks):Fin (M.next c+1) ↪o ℝ:=(M.marksAt c).orderEmbOfFin (M.card c)
theorem mark (c:M.tracks) (i:Fin (M.next c+1)):M.t c i∈M.marksAt c:=(M.order c i).property
theorem index {c:M.tracks} {x:ℝ} (mx:x∈M.marksAt c):M.t c ((M.order c).symm ⟨x,mx⟩)=x:=congrArg Subtype.val ((M.order c).apply_symm_apply ⟨x,mx⟩)
theorem no_mark (c:M.tracks) (i:Fin (M.next c)) {r:ℝ} (lo:M.t c i.castSucc<r) (hi:r<M.t c i.succ):r∉M.marksAt c:=by
  intro m;let k:=(M.order c).symm ⟨r,m⟩
  have q:M.t c k=r:=M.index m
  rw [←q] at lo hi;have l:=((M.t c).lt_iff_lt).mp lo;have h:=((M.t c).lt_iff_lt).mp hi
  change i.val < k.val at l;change k.val < i.val+1 at h;omega
abbrev Atom:=(c:M.tracks)×Fin (M.next c)
def piece (i:M.Atom):Piece:=⟨i.1.val,M.t i.1 i.2.castSucc,M.t i.1 i.2.succ⟩
theorem forward (i:M.Atom):(M.piece i).s<(M.piece i).t:=(M.t i.1).strictMono Fin.castSucc_lt_succ
theorem unique_interior (i j:M.Atom) {r:ℝ} (inside:Inside (M.piece i) r)
    (inter:point (M.piece i).c r∈locus (M.piece j)):i=j:=by
  obtain ⟨s,hs,same⟩:=inter
  have ir:(M.piece i).s<r ∧ r<(M.piece i).t:=inside.resolve_right (fun p=>((M.forward i).trans p.1).not_gt p.2)
  have js:(M.piece j).s ≤ s ∧ s ≤ (M.piece j).t:=by simpa only [uIcc_of_le (M.forward j).le,mem_Icc] using hs
  by_cases h:i.1=j.1
  · rcases i with ⟨c,i⟩;rcases j with ⟨d,j⟩;change c=d at h;subst d
    have sr:s=r:=(point_inj c.val) same;subst s
    have l:(M.t c) i.castSucc < (M.t c) j.succ:=ir.1.trans_le js.2
    have u:(M.t c) j.castSucc < (M.t c) i.succ:=js.1.trans_lt ir.2
    have hl: i.val < j.val+1:=(M.t c).lt_iff_lt.mp l;have hu:j.val < i.val+1:=(M.t c).lt_iff_lt.mp u
    have eq:i=j:=Fin.ext (by omega);subst j;rfl
  · have diff:i.1.val≠j.1.val:=fun eq=>h (Subtype.ext eq)
    have low:=bounded M.nonneg (M.mark i.1 i.2.castSucc);have hi:=bounded M.nonneg (M.mark i.1 i.2.succ)
    exact False.elim ((M.no_mark i.1 i.2 ir.1 ir.2) (hit diff j.1.property ⟨low.1.trans ir.1.le,ir.2.le.trans hi.2⟩ ⟨s,same⟩))
#print axioms meetings
#print axioms unique_interior
end Grid
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Mesh
