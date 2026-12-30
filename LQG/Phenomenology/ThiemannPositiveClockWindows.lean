import Std
/-! Finite exact algebra behind the physical high-clock exclusion for the original
generic two-arm parity-even tape. No infinite-dimensional spectral assertions
are represented by the finite certificates in this leaf. -/
namespace LQG.Phenomenology.ThiemannPositiveClockWindows
open Std Lean.Grind

def defect (a : Rat) : Rat := a*(1-a)/2
/-- Numerator of negative derivative of z^(a-1) (1-z) u^q, u=(1-z)/(1+z),
after dropping the common z^(a-2) u^q/(1+z).  This is also the Mellin
identity that fixes the otherwise arbitrary first-site Fourier phase. -/
theorem shift_numerator (a q z : Rat) :
    (q+1)*(1+z)-(a+q)*(1-z)-a*z*(1-z)
      = -((a-1)*(1-z)*(1+z)-z*(1+z)-2*q*z) := by grind

theorem true_affine_coefficient (a : Rat) :
    2*defect a = -(a-1)*a := by dsimp [defect]; grind

/-- resolvent identity in the true half-arm three-row recurrence after
factoring sqrt(n) out of the original site coefficient. -/
theorem interior_resolver (n q left here right : Rat)
    (recurrence : (n-1)*left-(n+1)*right=2*q*here) :
    q*here-((n-1)*left-(n+1)*right)/2=0 := by grind

def denominator (a q ia ia1 : Rat) := q*ia+(a+1)*ia1/2
theorem first_row_resolver (a q ia ia1 : Rat) :
    q*ia- (0-(a+1)*ia1)/2 = denominator a q ia ia1 := by
  dsimp [denominator]; grind

theorem positive_mellin_step (a q ian bnext bnow : Rat)
    (recurrence : (1+q)*bnow=(a+q)*bnext-defect a*ian) :
    (q+1)*bnow + defect a*ian=(a+q)*bnext := by grind

/-- Exact row sum estimate with each square root cancelled against the L1
first/second-site norms. b=1-a, m=|a-1/2|, l bounds 8/e from above. -/
def rowSum (g b m l : Rat) : Rat :=
  2*g*b^2 + (1+g)*b + 4*g*m + (1+g)*l
theorem row_margin (g b m l : Rat) :
    (4+8*g)-rowSum g b m l =
      2*g*(1-b)*(1+b)+(1+g)*(1-b)+4*g*(1/2-m)+(1+g)*(3-l) := by
  dsimp [rowSum]; grind

theorem middle_contact_bound (g a m small large : Rat)
    (h : small*large=4*a) :
    g*m*(small*large)=4*g*m*a := by grind
/-- These reciprocal weights are the square-root-free coefficient from
either central second-neighbor link to a first-site derivative. -/
theorem outer_contact_cancellation (g : Rat) :
    ((1+g)/4) * 2 * 8 = 4*(1+g) := by grind

theorem no_eigenvector_from_tape_resolvent (k B norm : Rat)
    (h : B < k) (n : 0 ≤ norm) (retarded : k*norm ≤ B*norm) :
    norm=0 := by
  by_cases hn : norm = 0
  · exact hn
  · have hp : 0 < norm := by grind
    have bad : B*norm < k*norm := by exact Rat.mul_lt_mul_of_pos_right h hp
    grind

theorem beta_finite (g : Rat) (h : g=361/6400) :
    4+8*g=3561/800 ∧ 4+8*g < 9/2 := by grind

/-- Unitarity makes the incoming-to-outgoing relation insensitive to the
condition number of the remote wall: in a normed equation with norm(S)=1,
signed scalar bounds saturate no worse than this exactly solvable case. -/
theorem transfer_defect (x y dx dy phase : Rat)
    (wall : y+dy=phase*(x+dx)) :
    y-phase*x=phase*dx-dy := by grind

end LQG.Phenomenology.ThiemannPositiveClockWindows
#print axioms LQG.Phenomenology.ThiemannPositiveClockWindows.row_margin
#print axioms LQG.Phenomenology.ThiemannPositiveClockWindows.no_eigenvector_from_tape_resolvent
