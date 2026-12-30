import Std
/-! No finite-rank factor in this thermal-clock error.  Let (w,x)
range over a finite measure on [0,1]; in the signed microscopic model
x is abs(transfer eigenvalue)/spectral radius and w is its positive
weight at one anchoring even physical time.  For p extra steps and k
steps of rounding, the loss is between zero and k/(p+1) of the mass.
Works over any ordered commutative ring, without dividing by the base
trace, assuming a spectral gap, or fixing the Hilbert-space dimension. -/
namespace LQG.Continuum.PhysicalClock
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem pow_pos' {x:R}(hx:0 ≤ x)(n:Nat):0 ≤ x^n:=by
 induction n with
 | zero=>rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
 | succ n ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih hx

private theorem power_step {x:R}(lo:0 ≤ x)(hi:x ≤ 1)(p:Nat):
 x^(p+1) ≤ x^p:=by
 rw [Semiring.pow_succ]
 have H:=OrderedRing.mul_le_mul_of_nonneg_left hi (pow_pos' lo p)
 simpa only [Semiring.mul_one] using H

/-- Sum the decreasing geometric increments from the inside rather than
bounding each eigenmode by a common rank. -/
theorem one_grid_cell {x:R}(lo:0 ≤ x)(hi:x ≤ 1)(p:Nat):
 ((p:R)+1)*(x^p-x^(p+1)) ≤ 1-x^(p+1):=by
 induction p with
 | zero=>simp only [Semiring.natCast_zero,Semiring.pow_zero,Semiring.pow_succ,Semiring.one_mul];grind
 | succ p ih=>
   have step:=power_step lo hi p
   have drop:0 ≤ x^p-x^(p+1):=by grind
   have shrink:=OrderedRing.mul_le_mul_of_nonneg_left hi drop
   have cmp:x^(p+1)-x^(p+1+1) ≤ x^p-x^(p+1):=by
     rw [Semiring.pow_succ x (p+1),Semiring.pow_succ x p] at *;grind
   have cp:0 ≤ (p:R)+1:=by have := OrderedRing.natCast_nonneg (R:=R) (a:=p);grind
   have H:=OrderedRing.mul_le_mul_of_nonneg_left cmp cp
   rw [Semiring.natCast_succ];grind

theorem scalar_grid {x:R}(lo:0 ≤ x)(hi:x ≤ 1)(p k:Nat):
 0 ≤ x^p-x^(p+k) ∧ ((p:R)+1)*(x^p-x^(p+k)) ≤ (k:R):=by
 induction k with
 | zero=>simp only [Nat.add_zero,Semiring.natCast_zero];grind
 | succ k ih=>
   have D:=power_step lo hi (p+k)
   have bound:=one_grid_cell lo hi (p+k)
   have tail:=pow_pos' lo (p+k+1)
   have le:(p:R)+1 ≤ ((p+k:R)+1):=by
     have := OrderedRing.natCast_nonneg (R:=R) (a:=k);grind
   have h:=OrderedRing.mul_le_mul_of_nonneg_right le (show 0 ≤ x^(p+k)-x^(p+k+1) by grind)
   rw [Semiring.natCast_add] at bound
   rw [Semiring.natCast_succ]
   change _ ∧ ((p:R)+1)*(x^p-x^(p+k+1)) ≤ (k:R)+1
   grind

def clockSum (L:List (R×R))(n:Nat):R:=(L.map (fun z=>z.1*z.2^n)).foldr (·+·) 0
/-- Anonymous, repeated and vanishing modes are allowed. -/
theorem weighted_grid (L:List (R×R))(ok:∀z∈L,0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1)(p k:Nat):
 0 ≤ clockSum L p-clockSum L (p+k) ∧
 ((p:R)+1)*(clockSum L p-clockSum L (p+k)) ≤ (k:R)*clockSum L 0:=by
 induction L with
 | nil=>simp only [clockSum,List.map_nil,List.foldr_nil];grind
 | cons z L ih=>
   have H:=ok z (by simp)
   have T:=ih (fun a aL=>ok a (by simp [aL]))
   have S:=scalar_grid H.2.1 H.2.2 p k
   have low:=OrderedRing.mul_nonneg H.1 S.1
   have high:=OrderedRing.mul_le_mul_of_nonneg_left S.2 H.1
   simp only [clockSum,List.map_cons,List.foldr_cons,Semiring.pow_zero,Semiring.mul_one] at T ⊢
   grind
#print axioms weighted_grid
end LQG.Continuum.PhysicalClock
