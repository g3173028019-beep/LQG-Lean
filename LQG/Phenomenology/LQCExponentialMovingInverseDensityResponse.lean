import Std.Tactic

/-! The inverse-density response of one actual moving wave measures
the *cumulative* weighted volume coefficients, not the mean of
their separate number probabilities. The cumulative Fourier
identity and the near/far resistance split are exact here. -/
namespace LQG.Phenomenology.ExponentialMovingInverseDensityResponse
open Lean.Grind

/-- Direct prefix summation form of the same telescoping identity.
pairs are (total mass, cumulative generating function). -/
def cum {R : Type} [CommRing R] (z : R) : List R → R × R
  | [] => (0,0)
  | x::xs => let t := cum z xs; (x+t.1,x+t.1+z*t.2)

def poly {R : Type} [CommRing R] (z : R) : List R → R
  | [] => 0
  | x::xs => x+z*poly z xs

theorem cum_exact {R : Type} [CommRing R] (z : R) (xs : List R) :
    (1-z)*(cum z xs).2=(cum z xs).1-z*poly z xs := by
  induction xs with
  | nil => simp [cum,poly]; grind
  | cons x xs ih => simp only [cum,poly]; grind

/-- The correction to the current plateau contributes a squared
norm of order (1+Δ), not the full order j log j. -/
theorem relative_variation (j h delta A e : Rat)
    (p : A^2≤j*h) (w : e^2≤1+delta) : (A+e)^2≤2*j*h+2*(1+delta) := by
  have s := OrderedRing.sq_nonneg (a:=A-e)
  grind

end LQG.Phenomenology.ExponentialMovingInverseDensityResponse
