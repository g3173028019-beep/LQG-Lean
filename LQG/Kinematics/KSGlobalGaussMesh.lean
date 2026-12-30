import Std.Tactic

/-! Finite transported-loop estimate used in a genuinely growing cubic
AL graph. Scalar component sums give the exact vector telescope and
the full pair-square Cauchy defect for every finite loop length. -/
namespace LQG.Kinematics.KS.GlobalGaussMesh
open Lean.Grind
variable {R : Type} [CommRing R]

def sumR : List R → R
  | [] => 0
  | a::xs => a+sumR xs
def countR : List R → R
  | [] => 0
  | _::xs => 1+countR xs
def sqsum : List R → R
  | [] => 0
  | a::xs => a^2+sqsum xs
def diffWith (a : R) : List R → R
  | [] => 0
  | b::xs => (a-b)^2+diffWith a xs
def pairDefect : List R → R
  | [] => 0
  | a::xs => diffWith a xs+pairDefect xs

theorem diffWith_expand (a : R) (xs : List R) :
    diffWith a xs=countR xs*a^2-2*a*sumR xs+sqsum xs := by
  induction xs with
  | nil => simp [diffWith,countR,sumR,sqsum] <;> grind only
  | cons b xs ih =>
    simp only [diffWith,countR,sumR,sqsum,ih]
    grind only

theorem exact_cauchy_defect (xs : List R) :
    countR xs*sqsum xs-(sumR xs)^2=pairDefect xs := by
  induction xs with
  | nil => simp [countR,sqsum,sumR,pairDefect] <;> grind only
  | cons a xs ih =>
    simp only [countR,sqsum,sumR,pairDefect,diffWith_expand,←ih]
    grind only

def successive (a : R) : List R → List R
  | [] => []
  | b::xs => (a-b)::successive b xs

/-- Apply to the successive covectors after transporting each back
with the actual loop prefix. The first and last terms are precisely
the base vector and its transformed holonomy vector. -/
theorem finite_telescope (a b : R) (xs : List R) :
    sumR (successive a (xs++[b]))=a-b := by
  induction xs generalizing a with
  | nil => simp [successive,sumR] <;> grind only
  | cons x xs ih =>
    simp only [List.cons_append,successive,sumR,ih]
    grind only

end LQG.Kinematics.KS.GlobalGaussMesh
