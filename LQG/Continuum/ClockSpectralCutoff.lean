import Std
/-! Unweighted trace-class tail control, for spectra which have not been
divided by their largest eigenvalue. For a finite spectrum x >= 0 and
an anchor bound sum x <= B, at most B/delta modes above delta suffice:
at every later integer clock r+1 the lost trace is at most B*delta^r.
No degeneracy, ordering, dimension, gap or common space is assumed. -/
namespace LQG.Continuum.SpectralTail
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

def totalPower (n:Nat):List R→R
 | []=>0
 | x::L=>x^n+totalPower n L
def resolved (δ:R):List R→List R
 | []=>[]
 | x::L=>if x ≤ δ then resolved δ L else x::resolved δ L
private theorem ppos {x:R}(p:0 ≤ x)(r:Nat):0 ≤ x^r:=by
 induction r with
 | zero=>rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
 | succ r ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih p
private theorem cmp {x y:R}(p:0 ≤ x)(h:x ≤ y)(r:Nat):x^r ≤ y^r:=by
 induction r with
 | zero=>rw [Semiring.pow_zero,Semiring.pow_zero];grind
 | succ r ih=>
   have a:=OrderedRing.mul_le_mul_of_nonneg_right ih p
   have b:=OrderedRing.mul_le_mul_of_nonneg_left h (ppos (show 0 ≤ y by grind) r)
   rw [Semiring.pow_succ,Semiring.pow_succ];grind
/-- The same retained modes approximate every later clock. The r=0
bound is only B; compactness at the anchoring time does not follow. -/
theorem cutoff (xs:List R)(δ:R)(d0:0 ≤ δ)(pos:∀x∈xs,0 ≤ x)(r:Nat):
 (((resolved δ xs).length:Nat):R)*δ ≤ totalPower 1 xs ∧
 0 ≤ totalPower (r+1) xs-totalPower (r+1) (resolved δ xs) ∧
 totalPower (r+1) xs-totalPower (r+1) (resolved δ xs) ≤ totalPower 1 xs*δ^r:=by
 induction xs with
 | nil=>simp only [resolved,totalPower,List.length_nil,Semiring.natCast_zero];grind
 | cons x L ih=>
   have h:=ih (fun y q=>pos y (by simp [q]))
   have px:=pos x (by simp)
   by_cases low:x ≤ δ
   · have q:=OrderedRing.mul_le_mul_of_nonneg_right (cmp px low r) px
     have u:=ppos px (r+1)
     simp only [resolved,if_pos low,totalPower,Semiring.pow_one]
     rw [Semiring.pow_succ x r] at u ⊢
     grind
   · have pδ:=ppos d0 r
     have u:=OrderedRing.mul_nonneg px pδ
     have le:δ ≤ x:=by grind
     simp only [resolved,if_neg low,totalPower,Semiring.pow_one,List.length_cons,Semiring.natCast_succ]
     grind

/-- Success condition directly usable for a requested absolute
longer-clock trace budget; positive δ is needed only to divide the
cardinality inequality by it. -/
theorem finite_rank_budget (xs:List R){δ B ε:R}(d0:0 ≤ δ)(pos:∀x∈xs,0 ≤ x)
 (mass:totalPower 1 xs ≤ B)(r:Nat)(budget:B*δ^r ≤ ε):
 (((resolved δ xs).length:Nat):R)*δ ≤ B ∧
 0 ≤ totalPower (r+1) xs-totalPower (r+1) (resolved δ xs) ∧
 totalPower (r+1) xs-totalPower (r+1) (resolved δ xs) ≤ ε:=by
 have a:=cutoff xs δ d0 pos r
 have m:=OrderedRing.mul_le_mul_of_nonneg_right mass (ppos d0 r)
 grind
#print axioms finite_rank_budget
end LQG.Continuum.SpectralTail
