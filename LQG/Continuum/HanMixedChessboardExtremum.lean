import Std
/-! Finite chessboard estimate for non-dyadic even block grids. This
finite proof allows any real functional with the actual OS Cauchy–
Schwarz cuts. Normalizing each observable by its fully disseminated
moment reduces the bound to showing that a maximum is homogeneous.
The tie-breaker is not the number of colors: it is the number of
disagreeing nearest-neighbor bonds on the torus. -/
namespace LQG.Continuum.MixedChess
open Lean.Grind Std
variable {α : Type} [DecidableEq α]
/-- Each unoriented lattice bond after cutting at two parallel seams.
After folding a half back, the copied interior edges carry their old
pair of labels in reverse order. Seams now identify labels exactly. -/
structure Cut (α : Type) where
 left  : List (α × α)
 right : List (α × α)
 seams : List (α × α)
def diffEdges : List (α × α) → Nat
 | [] => 0
 | (a,b)::es => (if a=b then 0 else 1) + diffEdges es
private theorem append_diff (es ts : List (α × α)) :
 diffEdges (es++ts) = diffEdges es + diffEdges ts := by
 induction es with
 | nil => simp [diffEdges]
 | cons e es ih => obtain ⟨a,b⟩ := e; simp only [List.cons_append,diffEdges,ih]; omega
private theorem reverseEdge (es : List (α × α)) :
 diffEdges (es.map Prod.swap) = diffEdges es := by
 induction es with
 | nil => rfl
 | cons e es ih => obtain ⟨a,b⟩ := e; simp [diffEdges,eq_comm,ih]
private theorem faithfulSeam (es : List (α × α)) :
 diffEdges (es.map (fun e => (e.1,e.1)))=0 ∧
 diffEdges (es.map (fun e => (e.2,e.2)))=0 := by
 induction es with
 | nil => exact ⟨rfl,rfl⟩
 | cons e es ih => simp [diffEdges,ih]
def original (c : Cut α) := c.left ++ c.right ++ c.seams
def foldedL (c : Cut α) :=
 c.left ++ c.left.map Prod.swap ++ c.seams.map (fun e=>(e.1,e.1))
def foldedR (c : Cut α) :=
 c.right ++ c.right.map Prod.swap ++ c.seams.map (fun e=>(e.2,e.2))
theorem cut_identity (c : Cut α) :
 diffEdges (foldedL c) + diffEdges (foldedR c) + 2*diffEdges c.seams =
 2*diffEdges (original c) := by
 simp only [foldedL,foldedR,original,append_diff,reverseEdge,
   (faithfulSeam c.seams).1,(faithfulSeam c.seams).2];omega
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
/-- If the absolute mixed moment attains its positive maximum z,
Cauchy–Schwarz forces BOTH left/right disseminations to attain z. -/
theorem saturates {a b z:R} (ap:0≤a)(bp:0≤b)(zp:0<z)
 (az:a≤z)(bz:b≤z)(cs:z^2≤a*b):a=z ∧ b=z := by
 have L:=OrderedRing.mul_le_mul_of_nonneg_left bz ap
 have T:=OrderedRing.mul_le_mul_of_nonneg_right az bp
 constructor
 · by_cases eq:a=z
   · exact eq
   · have P:=OrderedRing.mul_pos (show 0<z-a by grind) zp;grind
 · by_cases eq:b=z
   · exact eq
   · have P:=OrderedRing.mul_pos (show 0<z-b by grind) zp;grind
/-- A finite pool permits a constructive maximal-modulus,
minimal-disagreement labelling. This also covers a degenerate
functional with ties everywhere. -/
def beats (w : σ→R)(d : σ→Nat)(x y:σ) : Prop :=
 w y≤w x ∧ (w y=w x→d x≤d y)
variable [DecidableLT R] [DecidableEq R]
def choose (w : σ→R)(d : σ→Nat)(x y:σ) : σ :=
 if w x<w y then y else if w x=w y ∧ d y<d x then y else x
private theorem choose_top (w : σ→R)(d : σ→Nat)(x y:σ) :
 beats w d (choose w d x y) x ∧ beats w d (choose w d x y) y := by
 unfold choose
 split
 · unfold beats;grind
 · split <;> unfold beats <;> grind
omit [DecidableLT R] [DecidableEq R] in
private theorem beats_trans {w : σ→R}{d : σ→Nat}{x y z:σ}
 (a:beats w d x y)(b:beats w d y z):beats w d x z := by
 unfold beats at *;grind
def winner (w : σ→R)(d : σ→Nat) : List σ→σ→σ
 | [], x=>x
 | y::ys,x=>winner w d ys (choose w d x y)
theorem extremum (w : σ→R)(d : σ→Nat)(l:List σ)(x:σ) :
 beats w d (winner w d l x) x ∧ ∀y∈l, beats w d (winner w d l x) y := by
 induction l generalizing x with
 | nil=>simp_all [winner,beats]
 | cons a l ih=>
   have I:=ih (choose w d x a); have C:=choose_top w d x a
   constructor
   · exact beats_trans I.1 C.1
   · intro y hy;rcases List.mem_cons.mp hy with h|h
     · subst y;exact beats_trans I.1 C.2
     · exact I.2 y h
/-- Quantified directly on finite configurations (the pool covers σ).
A true reflection cut through a bad bond strictly lowers total
disagreement over both copies. Thus no maximizer above one exists
if every homogeneous dissemination has normalized modulus ≤1. -/
theorem chessboard_max (w : σ→R)(d : σ→Nat)(l:List σ)(seed:σ)(all:∀s,s∈l)
 (nonneg:∀s,0≤w s)(constant:∀s,d s=0→w s≤1)
 (reflect:∀s,0<d s→∃a b,w s^2≤w a*w b ∧ d a+d b<2*d s) :
 ∀s,w s≤1 := by
 let z:=winner w d l seed
 have top:∀s, beats w d z s:=fun s=>(extremum w d l seed).2 s (all s)
 have cap:w z≤1:=by
   by_cases h:w z≤1
   · exact h
   · have hp:0<w z:=by have po:0<(1:R):=OrderedRing.zero_lt_one;grind
     have dd:0<d z:=by by_cases g:d z=0;exact False.elim (h (constant z g));omega
     obtain ⟨a,b,cs,less⟩:=reflect z dd
     have sat:=saturates (nonneg a) (nonneg b) hp (top a).1 (top b).1 cs
     have la: d z≤d a:=(top a).2 sat.1;have lb:d z≤d b:=(top b).2 sat.2;omega
 intro s;have H: w s≤w z:=(top s).1;grind
#print axioms cut_identity
#print axioms saturates
#print axioms chessboard_max
end LQG.Continuum.MixedChess
