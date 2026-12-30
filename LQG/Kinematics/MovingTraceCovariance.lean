import LQG.Kinematics.SpatialImageWilsonWords
/-! All finite spatial Wilson words, reversed and joined included:
moving-cut diffeomorphisms preserve actual holonomy and move the
exact compact spatial support, rather than a larger chart carrier. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut
open PL Set Filter MeasureTheory GermDiff
set_option backward.isDefEq.respectTransparency false
theorem trace_cons (e:Piece) (w:List Piece):trace (e::w)=locus e ∪ trace w:=by rw [show e::w=[e]++w from rfl,trace_append,trace_one]
theorem trace_compact (w:List Piece):IsCompact (trace w):=by
  induction w with
  | nil=>rw [trace_nil];exact isCompact_empty
  | cons e w ih=>rw [trace_cons];exact (isCompact_uIcc.image (Symmetry.point_cont e.c)).union ih
def reversed (e:Piece):Piece:=⟨e.c,e.t,e.s⟩
theorem reverse_locus (e:Piece):locus (reversed e)=locus e:=by simp [locus,reversed,uIcc_comm]
theorem reverse_hol (e:Piece) (z:Pin.Seed):hol (reversed e) z=(hol e z)⁻¹:=by simp [hol,rel,reversed]
def back:List Piece→List Piece
  | []=>[]
  | e::w=>back w++[reversed e]
theorem back_trace (w:List Piece):trace (back w)=trace w:=by
  induction w with
  | nil=>rfl
  | cons e w h=>rw [back,trace_append,h,trace_one,reverse_locus,trace_cons,union_comm]
theorem back_word (w:List Piece) (z:Pin.Seed):word (back w) z=(word w z)⁻¹:=by
  induction w with
  | nil=>simp [back,word]
  | cons e w h=>rw [back,word_append,h,show word [reversed e] z=hol (reversed e) z from by simp [word],reverse_hol];simp [word]
def imagePiece (F:GermDiff.spatial) (e:Piece):List Piece:=
  if h:e.s≤e.t then pieces (orderedRoute F e.c h) else back (pieces (orderedRoute F e.c (le_of_not_ge h)))
theorem image_locus (F:GermDiff.spatial) (e:Piece):trace (imagePiece F e)=F.val '' locus e:=by
  unfold imagePiece;split_ifs with h
  · rw [pieces_trace,locus,uIcc_of_le h]
  · rw [back_trace,pieces_trace,locus,uIcc_of_ge (le_of_not_ge h)]
theorem image_hol (F:GermDiff.spatial) (e:Piece) (z:Pin.Seed):word (imagePiece F e) z=hol e (T F z):=by
  unfold imagePiece;split_ifs with h
  · exact pieces_hol F _ z
  · rw [back_word,pieces_hol];simp [hol,rel]
def moved (F:GermDiff.spatial) (w:List Piece):List Piece:=w.flatMap (imagePiece F)
theorem moved_trace (F:GermDiff.spatial) (w:List Piece):trace (moved F w)=F.val '' trace w:=by
  induction w with
  | nil=>simp [moved,trace_nil]
  | cons e w h=>change trace (imagePiece F e++moved F w)=_;rw [trace_append,image_locus,h,trace_cons,image_union]
theorem moved_word (F:GermDiff.spatial) (w:List Piece) (z:Pin.Seed):word (moved F w) z=word w (T F z):=by
  induction w with
  | nil=>rfl
  | cons e w h=>change word (imagePiece F e++moved F w) z=_;rw [word_append,image_hol,h];rfl
#print axioms trace_compact
#print axioms moved_trace
#print axioms moved_word
end LQG.Kinematics.Graph.Curved.Atlas.Cut
