import Std
namespace LQG.Geometry.WindingRotorLadder
open Lean.Grind
section Weighted
variable {R A : Type} [CommRing R]
def last (a : A) : List A → A | [] => a | b::l => last b l
def plusPath (w : A → R) (d : A → A → R) (a : A) : List A → R | [] => 1 | b::l => w a*d a b*plusPath w d b l
def minusPath (w : A → R) (d : A → A → R) (a : A) : List A → R | [] => 1 | b::l => w b*d a b*minusPath w d b l
theorem balance (w : A → R) (d : A → A → R) (a : A) (p : List A) : w (last a p)*plusPath w d a p=w a*minusPath w d a p := by
 induction p generalizing a with
 | nil => dsimp only [last,plusPath,minusPath]
 | cons b l ih =>
   dsimp only [last,plusPath,minusPath]
   have q := congrArg (fun z : R => w a*d a b*z) (ih b)
   grind
end Weighted
def span : List Int → Int | [] => 0 | _::l => 1+span l
def height : List Int → Int | [] => 0 | a::l => a+height l
theorem bounds (l : List Int) (h : ∀x∈l, -1≤x ∧ x≤1) : -span l≤height l ∧ height l≤span l := by
 induction l with
 | nil => decide
 | cons a l ih =>
   have ha := h a (by simp)
   have r := ih (fun x hx => h x (by simp [hx]))
   dsimp only [height,span]; omega
theorem reaches (l : List Int) (h : ∀x∈l, -1≤x ∧ x≤1) (hf : height l=span l) : ∀x∈l,x=1 := by
 induction l with
 | nil => simp
 | cons a l ih =>
   have ha := h a (by simp)
   have hl : ∀x∈l,-1≤x ∧ x≤1 := fun x hx => h x (by simp [hx])
   have u := bounds l hl
   dsimp only [height,span] at hf
   have ht : height l=span l := by omega
   have aa : a=1 := by omega
   intro x hx
   rcases List.mem_cons.mp hx with eq | old
   · exact eq.trans aa
   · exact ih hl ht x old
#print axioms balance
#print axioms reaches
end LQG.Geometry.WindingRotorLadder
