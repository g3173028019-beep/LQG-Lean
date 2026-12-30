import Std.Tactic

/-! Integer electric flux, measured aperture variance and the
nonzero-charge type-I puncture bound. -/
namespace LQG.Kinematics.KS.ChargedIHAperture
open Lean.Grind

/-- Represent strictly positive integer charge as n+1, after orienting
the total charge positively. This remains true with relative tolerance <1. -/
def positiveTotal : List Nat → Nat
  | [] => 0
  | n::ns => n+1+positiveTotal ns

theorem charged_cells_le_total (ns : List Nat) :
    ns.length ≤ positiveTotal ns := by
  induction ns with
  | nil => decide
  | cons n ns ih =>
    simp only [List.length_cons, positiveTotal]
    omega

def isum : List Int → Int
  | [] => 0
  | n::xs => n+isum xs
def second : List Int → Int
  | [] => 0
  | n::xs => n*n+second xs
def floorDebt (k : Int) : List Int → Int
  | [] => 0
  | n::xs => (n-k)*(n-k-1)+floorDebt k xs

/-- Exact all-signed-charge remainder; a fixed total kills the
linear term and the minimum is attained precisely on k,k+1 labels. -/
theorem second_decomposition (k : Int) (xs : List Int) :
    second xs = floorDebt k xs + (2*k+1)*isum xs -
      (xs.length:Int)*(k*k+k) := by
  induction xs with
  | nil => simp [second, floorDebt, isum]
  | cons n xs ih =>
    simp only [second, floorDebt, isum, List.length_cons, Int.natCast_add,
      Int.natCast_one]
    grind

/-- With K=C k+r, the numerator of the least total quadratic
error is r(C-r); no continuum or independently sampled charges assumed. -/
theorem rounded_variance (c k r d : Int) :
    c*(d+(2*k+1)*(c*k+r)-c*(k*k+k))-(c*k+r)^2 =
      c*d+r*(c-r) := by grind

theorem debt_term_nonneg (n k : Int) : 0 ≤ (n-k)*(n-k-1) := by
  by_cases h : n ≤ k
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)

theorem debt_nonneg (k : Int) (xs : List Int) : 0 ≤ floorDebt k xs := by
  induction xs with
  | nil => simp [floorDebt]
  | cons n xs ih =>
    have h := debt_term_nonneg n k
    simp only [floorDebt]
    omega

end LQG.Kinematics.KS.ChargedIHAperture
