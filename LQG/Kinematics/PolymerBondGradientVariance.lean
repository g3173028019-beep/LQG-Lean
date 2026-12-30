import LQG.Kinematics.PolymerGraphBondCharges
import LQG.Kinematics.PolymerMeasuredWeylTrace
/-! Exact measured second moment of the bounded-link scalar gradient
sum at a marked graph. Adjacent bonds are not declared independent;
their opposite oriented dipole kets are actually orthogonal. A scalar
counterterm only changes the vacuum coefficient, not the bond variance. -/
namespace LQG.Kinematics.Polymer.Bond
open Lean.Grind Matter.Detours.Rig Polymer.Window.Weyl
variable {X K C:Type} [DecidableEq X] [CommRing K] [CommRing C]
variable (M:List X)(m:Motion X→Prop)
def carrier (s:K)(o:Basis M m K):Option (Arrow M)→Basis M m K
 | none=>o | some e=>channel M m e s o
theorem index_exact (s:K)(nz:s≠0)(sg:s≠ -s)(o:Basis M m K)(i j:Option (Arrow M)):
 carrier M m s o i=carrier M m s o j ↔ i=j:=by
 cases i with
 | none=>cases j with
   | none=>simp
   | some b=>simp [carrier,Ne.symm (off_base M m s nz o b)]
 | some a=>cases j with
   | none=>simp [carrier,off_base M m s nz o a]
   | some b=>simp [carrier,same_arrow M m s nz sg o]
def vertices {T:Type}(l:List T):List (Option T):=none::l.map some
theorem no_dup {T:Type}(l:List T)(u:l.Nodup):(vertices l).Nodup:=by
 apply List.nodup_cons.mpr;constructor
 · simp
 · apply List.Pairwise.map _ _ u;intro x y ne eq;exact ne (Option.some.inj eq)
def coeff (d:C)(w:Arrow M→C):Option (Arrow M)→C
 | none=>d | some a=> -w a
theorem mapped {A B:Type}(l:List A)(g:A→B)(k:B→C):
 fold (l.map g) k=fold l (fun a=>k (g a)):=by
 induction l with | nil=>rfl | cons a l ih=>simp only [List.map_cons,fold,ih]
theorem delta_amp {A B:Type} [DecidableEq A][DecidableEq B](l:List A)(nd:l.Nodup)(F:A→B)
 (inj:∀a b,F a=F b ↔ a=b) (S:Matter.Scalars C)(v w:A→C):
 amplitude S (fun (_:Nat) y=>y) (l.map (fun a=>(F a,v a))) (l.map (fun b=>(F b,w b))) 0=
 fold l (fun a=>S.bar (v a)*w a):=by
 unfold amplitude;rw [mapped];apply congr_fold;intro a ha;rw [mapped]
 rw [congr_fold l _ (fun b=>if a=b then S.bar (v a)*w b else 0) (by intro b _;simp only [inj])]
 rw [one_site l nd a (fun b=>S.bar (v a)*w b)];simp [ha]
def state (s:K)(o:Basis M m K)(l:List (Arrow M))(d:C)(w:Arrow M→C):List (Basis M m K × C):=
 (vertices l).map (fun a=>(carrier M m s o a,coeff M d w a))
theorem gram (S:Matter.Scalars C)[DecidableEq (Basis M m K)](s:K)(nz:s≠0)(sg:s≠ -s)(o:Basis M m K)
 (l:List (Arrow M))(nd:l.Nodup)(d e:C)(v w:Arrow M→C):
 amplitude S (fun (_:Nat) y=>y) (state M m s o l d v) (state M m s o l e w) 0=
 S.bar d*e + fold l (fun a=>S.bar (v a)*w a):=by
 classical
 unfold state;rw [delta_amp (vertices l) (no_dup l nd) _ (index_exact M m s nz sg o)]
 dsimp [vertices,fold,coeff];rw [mapped];congr 1;apply congr_fold;intro a _
 dsimp [coeff];rw [S.neg];grind
theorem fold_join {T:Type}(l h:List T)(f:T→C):fold (l++h) f=fold l f+fold h f:=by
 induction l with | nil=>dsimp [fold];grind | cons a l ih=>dsimp [fold];rw [ih];grind
/-- w is the actual symmetric unoriented edge weight; list l lists
each selected bond once. nd excludes repeated copies in l++reverse(l),
as holds for the forward edges of a cubic mesh. -/
theorem measured_variance (S:Matter.Scalars C) [DecidableEq (Basis M m K)](s:K)(nz:s≠0)(sg:s≠ -s)
 (o:Basis M m K)(l:List (Arrow M))(w:Arrow M→C)(sym:∀a∈l,w (rev M a)=w a)
 (nd:(l++l.map (rev M)).Nodup)(d:C):
 let v:=state M m s o (l++l.map (rev M)) d w
 amplitude S (fun (_:Nat) y=>y) v v 0=
 S.bar d*d+2*fold l (fun a=>S.bar (w a)*w a):=by
 change amplitude _ _ _ _ _=_
 rw [gram M m S s nz sg o _ nd,fold_join,mapped]
 have e:fold l (fun a=>S.bar (w (rev M a))*w (rev M a))=fold l (fun a=>S.bar (w a)*w a):=by
   apply congr_fold;intro a ha;rw [sym a ha]
 rw [e];grind
#print axioms gram
#print axioms measured_variance
end LQG.Kinematics.Polymer.Bond
