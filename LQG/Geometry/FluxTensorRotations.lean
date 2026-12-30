import LQG.Geometry.MagneticBendingPrecession
/-! Covariance of an arbitrary ordered multi-flux magnetic tensor,
with completely unequal inside leg bundles. Cartesian tensor
rotations are derived by the true constituent commutator, not
assumed after a factorization of fluctuating operators. -/
namespace LQG.Geometry.FluxTensorRotations
open Lean.Grind Std LQG.Geometry.CutCasimirTransport LQG.Geometry.MagneticCutTransitions
open LQG.Geometry.LabeledPauliEdges (Wf Config)
open LQG.Geometry.PhysicalPauliPermutations (Axis)
variable {A S R:Type} [CommRing R]
abbrev Ax:=List Axis
def localR (a b:Axis) (T:Axis→Wave S R):Wave S R:=
 match a,b with
 | .x,.y=>sm (-1) (T .z) | .y,.z=>sm (-1) (T .x) | .z,.x=>sm (-1) (T .y)
 | .y,.x=>T .z | .z,.y=>T .x | .x,.z=>T .y
 | _,_=>fun _=>0
def rotate (a:Axis) : Ax→(Ax→Wave S R)→Wave S R
 | [],_=>fun _=>0
 | b::qs,T=>add (localR a b (fun c=>T (c::qs))) (rotate a qs (fun z=>T (b::z)))

theorem local_natural (Q:Single S R) (H:lin Q) (a b:Axis) (T:Axis→Wave S R):
 Q (localR a b T)=localR a b (fun c=>Q (T c)) := by
 cases a <;> cases b <;> simp only [localR,map_sm _ H,lin_zero _ H (T .x)]
theorem natural (Q:Single S R) (H:lin Q) (a:Axis) (e:Ax) (T:Ax→Wave S R):
 Q (rotate a e T)=rotate a e (fun v=>Q (T v)) := by
 induction e generalizing T with
 | nil=>exact lin_zero _ H (T [])
 | cons b s ih=>simp only [rotate,map_add _ H,local_natural _ H,ih]

theorem rotate_mix (a:Axis) (e:Ax) (x y:R) (F G:Ax→Wave S R):
 rotate a e (fun v=>mix x y (F v) (G v))=mix x y (rotate a e F) (rotate a e G) := by
 induction e generalizing F G with
 | nil=>funext s;simp [rotate,mix];grind
 | cons b v ih=>
  funext s
  have h:=congrFun (ih (fun z=>F (b::z)) (fun z=>G (b::z))) s
  cases a <;> cases b <;> simp only [rotate,localR,add,mix,sm] at * <;> grind

theorem alt_relation (a b:Axis) (T:Trio S R) (f:Wave S R):
 alt T a b f=sm (-1) (localR a b (fun c=>T c f)) := by
 cases a <;> cases b <;> funext s <;> simp only [alt,localR,sm] <;> grind

variable [DecidableEq A]
def word (i h:R):List (List A)→Ax→Single (Config A) R
 | [],[],f=>f
 | u::us,a::ax,f=>J i h u a (word i h us ax f)
 | _,_,_=>fun _=>0
theorem wordlin (i h:R) (L:List (List A)) (v:Ax):lin (word i h L v) := by
 induction L generalizing v with
 | nil=>cases v with
        | nil=>intro x y f g;rfl
        | cons a v=>intro x y f g;funext s;simp only [word,mix];grind
 | cons u L ih=>
   cases v with
   | nil=>intro x y f g;funext s;simp only [word,mix];grind
   | cons a v=>intro x y f g;simp only [word,ih v x y,Jlin i h u a x y]

/-- The exact intertwining identity is valid at every Cartesian tensor
component and all magnetic configurations; covariance is not supplied
as an extra input to this theorem. -/
theorem covariant (i h:R) (ii:i*i= -1) (hh:2*h=1) (cut:List A) (nd:cut.Nodup)
 (Ls:List (List A)) (inc:∀u∈Ls,∀v∈u,v∈cut) (a:Axis) (e:Ax) (f:Wf A R):
 J i h cut a (word i h Ls e f)=sub (word i h Ls e (J i h cut a f))
  (sm i (rotate a e (fun v=>word i h Ls v f))) := by
 induction Ls generalizing e with
 | nil=>
  cases e with
  | nil=>funext s;simp only [word,rotate,sub,sm];grind
  | cons b e=>
    have zeroF:(fun v=>word i h [] (b::v) f)=(fun _=>fun _=>0):=rfl
    have lz (e:Ax):rotate a e (fun _=>fun _=>(0:R))=(fun _ : Config A=>0):=by
      induction e with
      | nil=>rfl
      | cons c e ih=>cases a <;> cases c <;> funext s <;> simp only [rotate,localR,sm,add] at * <;> grind
    funext s;have q:=congrFun (lin_zero _ (Jlin i h cut a) f) s
    cases a <;> cases b <;> simp only [word,rotate,localR,sm,sub,add,lz] at * <;> grind
 | cons u L ih=>
  cases e with
  | nil=>
    have z:=lin_zero _ (Jlin i h cut a) f
    funext s;have q:=congrFun z s;simp only [word,rotate,sub,sm] at *;grind
  | cons b e=>
    have jcov:=genuine_vector i h ii hh u cut nd (inc u (.head _)) a b (word i h L e f)
    have tail:=ih (fun u hu=>inc u (.tail _ hu)) e
    rw [alt_relation] at jcov
    have n:=natural (J i h u b) (Jlin i h u b) a e (fun v=>word i h L v f)
    funext s;have q:=congrFun jcov s
    have rr:=congrArg (fun g=>J i h u b g s) tail
    rw [map_sub _ (Jlin i h u b),map_sm _ (Jlin i h u b),n] at rr
    simp only [word,rotate,sub,sm,add] at *
    grind
#print axioms covariant
end LQG.Geometry.FluxTensorRotations
