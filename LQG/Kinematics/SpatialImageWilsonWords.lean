import LQG.Kinematics.OrderedSpatialSubdivision
import LQG.Kinematics.PrivateArcWilsonLaw
/-! The finite word of a general moving-cut spatial image has both
the genuine SU(2) parallel transport and precisely the spatial
image of the unparametrized original trace; no enlarged support. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut
open PL Set Filter MeasureTheory GermDiff
set_option backward.isDefEq.respectTransparency false
def locus (e:Piece):Set Point:=point e.c '' uIcc e.s e.t
theorem trace_nil:trace []=∅:=by ext p;simp [trace]
theorem trace_one (e:Piece):trace [e]=locus e:=by ext p;simp [trace,locus]
theorem trace_append (a b:List Piece):trace (a++b)=trace a ∪ trace b:=by
  ext p;constructor
  · rintro ⟨e,he,h⟩;rcases List.mem_append.mp he with l|r;exact Or.inl ⟨e,l,h⟩;exact Or.inr ⟨e,r,h⟩
  · rintro (⟨e,he,h⟩|⟨e,he,h⟩);exact ⟨e,List.mem_append_left _ he,h⟩;exact ⟨e,List.mem_append_right _ he,h⟩
def frozen (p:Point):Piece:=⟨.Z (p 0) (p 1),p 2,p 2⟩
theorem frozen_point (p:Point):point (frozen p).c (p 2)=p:=by funext i;fin_cases i <;> rfl
theorem frozen_locus (p:Point):locus (frozen p)={p}:=by change point (frozen p).c '' uIcc (p 2) (p 2)=_;simp [frozen_point]
theorem cell_image (F:Point≃ₜPoint) {c d:Track} {a b:ℝ} (le:a≤b) (im:∀t∈Icc a b,On F c d t):
    F '' (point c '' Icc a b)=locus ⟨d,par F c d a,par F c d b⟩:=by
  let f:=par F c d
  have inj:InjOn f (Icc a b):=by
    intro x hx y hy eq;apply point_inj c;apply F.injective;exact (im x hx).symm.trans ((congrArg (point d) eq).trans (im y hy))
  have mon:StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b):=(par_cont F c d).continuousOn.strictMonoOn_of_injOn_Icc' le inj
  have range:f '' Icc a b=uIcc (f a) (f b):=by
    rw [←uIcc_of_le le] at mon ⊢;rcases mon with inc|dec
    · exact (par_cont F c d).continuousOn.image_uIcc_of_monotoneOn inc.monotoneOn
    · exact (par_cont F c d).continuousOn.image_uIcc_of_antitoneOn dec.antitoneOn
  calc F '' (point c '' Icc a b)=(fun t=>F (point c t)) '' Icc a b:=Set.image_image ..
       _=(fun t=>point d (f t)) '' Icc a b:=Set.image_congr (fun t ht=>(im t ht).symm)
       _=point d '' (f '' Icc a b):=(Set.image_image ..).symm
       _=_:=by rw [range];rfl
def pieces {F:Point→Point} {c a b} (w:OrderedPath F c a b):List Piece:=match w with
  | .refl t=>[frozen (F (point c t))]
  | @OrderedPath.single _ _ d s t _ _=>[⟨d,par F c d s,par F c d t⟩]
  | .glue u v=>pieces u++pieces v
theorem pieces_trace (F:Point≃ₜPoint) {c a b} (w:OrderedPath F c a b):
    trace (pieces w)=F '' (point c '' Icc a b):=by
  induction w with
  | refl t=>simp [pieces,trace_one,frozen_locus]
  | single d dir h=>exact (trace_one _).trans (cell_image F dir.le h).symm
  | @glue a b e u v hl hr=>
    rw [pieces,trace_append,hl,hr,←image_union,←image_union,Icc_union_Icc_eq_Icc u.dir v.dir]
theorem pieces_hol (F:GermDiff.spatial) {c a b} (w:OrderedPath F.val c a b) (z:Pin.Seed):
    word (pieces w) z=rel (T F z) c a b:=by
  induction w with
  | refl t=>simp [pieces,word,hol,frozen,rel]
  | single d dir h=>
    simpa [pieces,word,hol] using (glue_interval F.val (T F) (local_T F) z c d (fun r hr=>h r (uIcc_of_le dir.le ▸ hr))).symm
  | glue l r hl hr=>rw [pieces,word_append,hl,hr];unfold rel;group
#print axioms pieces_trace
#print axioms pieces_hol
end LQG.Kinematics.Graph.Curved.Atlas.Cut
