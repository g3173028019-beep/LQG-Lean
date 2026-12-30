import LQG.Continuum.HanChessboardRate
/-! A reflection-compatible veto on many actual marks inside one fixed
block can be imposed EVERYWHERE on the exponentially growing physical
four-torus. The main algebra is NOT a union bound for a signed measure.
Differentiate the product of all block penalties, then reflect the
distinguished insertion. Each apparent bad denominator cancels against
its matching numerator INCLUDING at the limit of hard deletion.
A positive root of the entire partition obeys a uniform Lipschitz bound;
this prevents zero crossings rather than assuming that the deformed
weight is a positive microscopic probability. -/
namespace LQG.Continuum.HanBlockVeto
open Lean.Grind Std
variable {R:Type}[CommRing R]
/-- Full penalty of disjoint reflected copies = copied penalties times
the remaining unreflected ones. The insertion is B/(1−uB); in the
disseminated product it is exactly cancelled before integration. -/
def prod (f:α→R):List α→R
 | []=>1
 | x::xs=>f x*prod f xs
def tilt (u:R)(B:α→R)(i:α):R:=1-u*B i
def copyCost (B inv:α→R)(i:α):R:=B i*inv i
private theorem appended (f:α→R)(xs ys:List α):prod f (xs++ys)=prod f xs*prod f ys:=by
 induction xs with
 | nil=>simp only [List.nil_append,prod,Semiring.one_mul]
 | cons x l ih=>simp only [List.cons_append,prod,ih];grind
theorem no_singular_cost (B inv:α→R)(u:R)(copied blank:List α)
 (inverse:∀i∈copied,inv i*tilt u B i=1):
 prod (copyCost B inv) copied*prod (tilt u B) (copied++blank)=
 prod B copied*prod (tilt u B) blank:=by
 rw [appended]
 have H:prod (copyCost B inv) copied*prod (tilt u B) copied=prod B copied:=by
   induction copied with
   | nil=>simp only [prod,Semiring.one_mul]
   | cons x l ih=>
     have E:=inverse x (by simp)
     have F:=ih (fun i h=>inverse i (by simp [h]))
     simp only [prod,copyCost];grind
 grind
/-- The actual numerator is a polynomial in u. Its derivative is the
sum over all choices of the omitted penalty. This version never uses
division and is valid at u=1 as well. -/
def markDrop (B:α→R)(u:R):List α→R
 | []=>0
 | x::l=>B x*prod (tilt u B) l+tilt u B x*markDrop B u l
def propagate (F dF:α→R):List α→R
 | []=>0
 | x::l=>dF x*prod F l+F x*propagate F dF l
theorem derivative_product (B:α→R)(u:R)(xs:List α):
 propagate (tilt u B) (fun x=> -B x) xs= -markDrop B u xs:=by
 induction xs with
 | nil=>simp only [propagate,markDrop];grind
 | cons x xs ih=>simp only [propagate,markDrop,ih];grind
def sumL (f:α→R):List α→R
 | []=>0
 | x::l=>f x+sumL f l
theorem product_score (B inv:α→R)(u:R)(xs:List α)
 (ei:∀i∈xs,inv i*tilt u B i=1):
 markDrop B u xs=prod (tilt u B) xs*sumL (copyCost B inv) xs:=by
 induction xs with
 | nil=>simp only [prod,sumL,markDrop];grind
 | cons x xs ih=>
   have E:=ei x (by simp);have F:=ih (fun i h=>ei i (by simp [h]))
   simp only [markDrop,prod,sumL,F,copyCost];grind
/-- Four-dimensional open b-cube contains 6 (b−1)^2 b^2 COMPLETE
elementary plaquettes, not 6b⁴: all vertices of each measured square
must lie inside the half observable's block. -/
def completeFaces (b:Nat):Nat:=6*(b-1)^2*b^2
theorem four_cube_capacity : completeFaces 4=864 ∧ 544≤completeFaces 4:=by decide +kernel
/-- Sufficient strict margins using only π<3.142, log(1+1/50)>
1/50−(1/50)²/2. The second inequality explains why 543 cannot be
certified by THIS base and physical scaling. It is not a critical
physical population. -/
theorem exact_growth_margin :
 12*(1571/500:Rat)^2/11 < 544*(1/50-(1/50:Rat)^2/2) ∧
 543*(1/50-(1/50:Rat)^2/2+(1/50:Rat)^3/3)<12*(3141/1000:Rat)^2/11:=by decide +kernel
#print axioms no_singular_cost
#print axioms product_score
#print axioms exact_growth_margin
end LQG.Continuum.HanBlockVeto
