import Lean

/-! Finite spectral analogue of averaging the zero offset of a polymer
clock's momentum grid. The offset table may be a different permutation
in every energy row. Consequently it works for arbitrary polarized
spectral weights, not just a uniform, diagonal probability vector. -/
namespace LQG.Geometry.ALMScalarPolymerRigging
open Lean.Grind

def sumR {I : Type} : List I → (I→Rat) → Rat
  | [],_ => 0
  | i::is,f => f i+sumR is f

theorem sumAppend {I : Type} (xs ys : List I) (f : I→Rat) :
    sumR (xs++ys) f=sumR xs f+sumR ys f := by
  induction xs with
  | nil => simp only [List.nil_append,sumR];grind
  | cons i is ih => simp only [List.cons_append,sumR,ih];grind

theorem sumPerm {I : Type} {xs ys : List I} (h : xs.Perm ys) (f : I→Rat) :
    sumR xs f=sumR ys f := by
  induction h with
  | nil => rfl
  | cons i h ih => simp only [sumR];grind
  | swap i j l => simp only [sumR];grind
  | trans h k ih ik => exact ih.trans ik

theorem mapped {I J : Type} (xs : List I) (r : I→J) (f:J→Rat) :
    sumR (xs.map r) f=sumR xs (fun s=>f (r s)) := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons,sumR,ih]

theorem timesConstant {I : Type} (xs : List I) (f : I→Rat) (c : Rat) :
    sumR xs (fun i=>c*f i)=c*sumR xs f := by
  induction xs with
  | nil => simp only [sumR];grind
  | cons i is ih => simp only [sumR,ih];grind

theorem sumCong {I : Type} (xs : List I) (f g : I→Rat)
    (h : ∀ i, f i=g i) : sumR xs f=sumR xs g := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp only [sumR,h,ih]

/-- On the cyclic clock-grid analogue, each energy sees the very same
residual law. Apply separately to real and imaginary return factors. -/
theorem offsetAveragedKernel {I J E : Type}
    (es : List E) (steps : List I) (fund : List J)
    (r : E→I→J) (mass : E→Rat) (f : J→Rat)
    (perm : ∀ e, (steps.map (r e)).Perm fund) :
    sumR es (fun e => mass e*sumR steps (fun i=>f (r e i)))=
      sumR fund f * sumR es mass := by
  have one (e : E) : sumR steps (fun i=>f (r e i))=sumR fund f := by
    rw [←mapped steps (r e) f]
    exact sumPerm (perm e) f
  calc
    _=sumR es (fun e => sumR fund f*mass e) := by
      apply sumCong
      intro e
      rw [one]
      grind
    _=_ := timesConstant es mass (sumR fund f)

/-- A nonaligned pair of energies cannot both be close to the same
constrained polymer lattice without paying a Gaussian suppression. -/
theorem pairResidualCost (x y dist : Rat) (h : dist^2≤(x-y)^2) :
    dist^2≤2*(x^2+y^2) := by
  have hh := OrderedRing.sq_nonneg (a:=x+y)
  grind

/-- An independent clock offset on each segment factors off its
scalar fringe, not a projection onto an energy-congruence class. -/
theorem segmentProduct (a b c d z : Rat) :
    (a*c)*z*(b*d)=(a*b)*(c*z*d) := by grind

end LQG.Geometry.ALMScalarPolymerRigging
