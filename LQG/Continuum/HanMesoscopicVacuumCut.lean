import Init.Grind
/-! Nonoverlapping long tiles on a plane see all of a selected ij face
except the two wrap strips.  Mixed signed indicator moments, NOT a
signed probability union bound, pay for imposing the simultaneous cut. -/
namespace LQG.Continuum.MesoCut
open Lean.Grind Std
variable {R:Type} [CommRing R]
/-- At b=k+1, a b²-vertex plane tile contains precisely k² complete
positive ij plaquettes.  The deterministic omitted area is O(b). -/
theorem cut_count (k:Nat): k^2+(2*k+1)=(k+1)^2 ∧ 2*k+1≤2*(k+1):=by grind
/-- Boolean-cube evaluation of the actual polynomial of disjoint
bad labels. k selected sites multiply in batches after these expansions. -/
def allGood (a:List R):R:=match a with
 | []=>1
 | x::l=>(1-x)*allGood l
def expand (a:List R)(c:R):R:=match a with
 | []=>c
 | x::l=>expand l c+expand l (-x*c)
theorem signed_expansion (a:List R)(c:R):expand a c=c*allGood a:=by
 induction a generalizing c with
 | nil=>simp only [expand,allGood,Semiring.mul_one]
 | cons x l ih=>simp only [expand,allGood,ih];grind
/-- Cost is paid per NONEMPTY transverse plane, never on every
vacuum plane of an exponentially large box. -/
theorem sparse_cost (k n v c d:R) [LE R] [LT R] [LawfulOrderLT R]
 [IsLinearOrder R] [OrderedRing R] (h:0≤d)(nk:n≤k)(dk:d+d≤v):
 d*n-v*k≤ -(d*k) ∨ k<0:=by
 by_cases pos : k<0
 · exact Or.inr pos
 · have non:0≤k:=by grind
   have a:=OrderedRing.mul_le_mul_of_nonneg_left nk h
   have b:=OrderedRing.mul_le_mul_of_nonneg_right dk non
   left;grind
#print axioms cut_count
#print axioms signed_expansion
#print axioms sparse_cost
end LQG.Continuum.MesoCut
