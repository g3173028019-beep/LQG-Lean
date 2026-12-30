import LQG.Continuum.HanPhysicalStripWilson
/-! Expansion into COLOR WORDS PER LONG TILE, not per edge. This
compression is what permits center damping to dominate the matrix
sum even when both sides have fixed positive physical length. -/
namespace LQG.Continuum.MacroWilson
open Std Lean.Grind
def words {α:Type}(alphabet:List α):Nat→List (List α)
 | 0=>[[]]
 | n+1=>alphabet.flatMap fun a=>(words alphabet n).map (List.cons a)
private theorem flat_len {α β:Type}(xs:List α)(f:α→List β)(n:Nat)
 (H:∀x,(f x).length=n):(xs.flatMap f).length=xs.length*n:=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>simp [H,ih,Nat.add_mul,Nat.add_comm]
theorem color_words_per_tile {α:Type}(alphabet:List α)(n:Nat):
 (words alphabet n).length=alphabet.length^n:=by
 induction n with
 | zero=>simp [words]
 | succ n ih=>
   simp only [words];rw [flat_len (n:=alphabet.length^n) (H:=by intro x;simp [ih])]
   exact Nat.mul_comm .. |>.trans (Nat.pow_succ ..).symm
/-- Reanchoring flips a compact half-frame at every slot if the
anchor was flipped. In a site wedge this extra common sign cancels
EXACTLY, including open compressed color paths. -/
theorem wedge_sign (anchor incoming outgoing:Bool):
 (anchor ^^ incoming) ^^ (anchor ^^ outgoing)=incoming ^^ outgoing:=by
 cases anchor <;> cases incoming <;> cases outgoing <;> rfl
theorem accounted_perimeter (p n a b e:Nat)(span:p=n*b+a)(corners:a≤8*b)
 (internal:e+4=b):p≤n*e+4*n+8*b:=by subst b;rw [span,Nat.mul_add];omega
#print axioms color_words_per_tile
#print axioms wedge_sign
#print axioms accounted_perimeter
end LQG.Continuum.MacroWilson
