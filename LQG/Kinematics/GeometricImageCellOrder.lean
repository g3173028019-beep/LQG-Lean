import LQG.Kinematics.CofinalEmbeddedNetwork
/-! Moving a compact embedded path by a geometric homeomorphism and
splitting it at finite chart seams. Each nontrivial transformed piece
records its source interval; no phantom zero-length edges survive at
a seam. These facts use no AL lift or measure-preservation hypothesis. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
open PL Set Filter MeasureTheory GermDiff
set_option backward.isDefEq.respectTransparency false
structure Cell (F:Point≃ₜPoint) (c:Track) where
  lo:ℝ
  hi:ℝ
  strict:lo<hi
  d:Track
  onTrack:∀t∈Icc lo hi,On F c d t
variable {F:Point≃ₜPoint} {c:Track}
def Cell.dest (v:Cell F c):Piece:=⟨v.d,par F c v.d v.lo,par F c v.d v.hi⟩
theorem Cell.source_end (v:Cell F c):(src v.dest)=F (point c v.lo):=v.onTrack _ ⟨le_rfl,v.strict.le⟩
theorem Cell.target_end (v:Cell F c):(dst v.dest)=F (point c v.hi):=v.onTrack _ ⟨v.strict.le,le_rfl⟩
theorem Cell.nonzero (v:Cell F c):v.dest.s≠v.dest.t:=by
  intro h;exact v.strict.ne ((point_inj c) (F.injective (v.source_end.symm.trans ((congrArg (point v.d) h).trans v.target_end))))
theorem Cell.origin (v:Cell F c) {x:Point} (h:x∈locus v.dest):∃t∈Icc v.lo v.hi,F (point c t)=x:=by
  have eq:F '' (point c '' Icc v.lo v.hi)=locus v.dest:=cell_image F v.strict.le v.onTrack
  obtain ⟨_,⟨t,ht,rfl⟩,et⟩:=eq.symm ▸ h;exact ⟨t,ht,et⟩
theorem Cell.interior (v:Cell F c) {q:ℝ} (intr:Inside v.dest q):
    ∃t∈Ioo v.lo v.hi,F (point c t)=point v.dest.c q:=by
  have inside:q∈uIcc v.dest.s v.dest.t:=by rcases intr with h|h;exact mem_uIcc_of_le h.1.le h.2.le;exact mem_uIcc_of_ge h.1.le h.2.le
  obtain ⟨t,rng,eq⟩:=v.origin ⟨q,inside,rfl⟩
  have nlo:t≠v.lo:=by
    rintro rfl;have hq:v.dest.s=q:=(point_inj _) (v.source_end.trans eq)
    rcases intr with h|h;exact h.1.ne hq;exact h.2.ne hq.symm
  have nhi:t≠v.hi:=by
    rintro rfl;have hq:v.dest.t=q:=(point_inj _) (v.target_end.trans eq)
    rcases intr with h|h;exact h.2.ne hq.symm;exact h.1.ne hq
  exact ⟨t,⟨lt_of_le_of_ne rng.1 (Ne.symm nlo),lt_of_le_of_ne rng.2 nhi⟩,eq⟩
def cells {a b:ℝ} (p:OrderedPath F c a b):List (Cell F c):=match p with
  | .refl _=>[]
  | @OrderedPath.single _ _ d i j o h=>[⟨i,j,o,d,h⟩]
  | .glue l r=>cells l++cells r
theorem region {a b:ℝ} (p:OrderedPath F c a b) {v:Cell F c} (h:v∈cells p):a≤v.lo ∧ v.hi≤b:=by
  induction p with
  | refl=>simp [cells] at h
  | single d dir onTrack=>simp only [cells,List.mem_singleton] at h;subst v;exact ⟨le_rfl,le_rfl⟩
  | glue l r hl hr=>
    rcases List.mem_append.mp h with a|b
    · exact ⟨(hl a).1,(hl a).2.trans r.dir⟩
    · exact ⟨l.dir.trans (hr b).1,(hr b).2⟩
theorem ordered {a b:ℝ} (p:OrderedPath F c a b):(cells p).Pairwise (fun x y=>x.hi≤y.lo):=by
  induction p with
  | refl=>simp [cells]
  | single=>simp [cells]
  | glue l r hl hr=>exact List.pairwise_append.mpr ⟨hl,hr,fun x hx y hy=>(region l hx).2.trans (region r hy).1⟩
theorem empty_only {a b:ℝ} (p:OrderedPath F c a b) (h:cells p=[]):a=b:=by
  induction p with
  | refl=>rfl
  | single=>simp [cells] at h
  | glue l r hl hr=>have e:=List.append_eq_nil_iff.mp h;exact (hl e.1).trans (hr e.2)
def pieces {a b:ℝ} (p:OrderedPath F c a b):List Piece:=(cells p).map Cell.dest
theorem faithful_word (T:Pin.Seed→Pin.Seed) (ge:Local F T) {a b:ℝ} (p:OrderedPath F c a b) (z:Pin.Seed):
    word (pieces p) z=rel (T z) c a b:=by
  induction p with
  | refl r=>simp [pieces,cells,word,rel]
  | single d dir onTrack=>
    simpa [pieces,cells,Cell.dest,word,hol] using (glue_interval F T ge z c d (fun t h=>onTrack t (uIcc_of_le dir.le ▸ h))).symm
  | glue l r hl hr=>change word (((cells l++cells r).map Cell.dest)) z=_;rw [List.map_append,word_append];change word (pieces l) z*word (pieces r) z=_
                    rw [hl,hr];unfold rel;group
#print axioms Cell.interior
#print axioms ordered
#print axioms faithful_word
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Image
