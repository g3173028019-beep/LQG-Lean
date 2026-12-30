import Lean

/-! Finite-support spectral identities for a real polymer momentum clock.
Bin splitting uses actual refined energy data; the matter labels are
orthogonal labels, not a postulated self-adjoint field operator. -/
namespace LQG.Geometry.ALMPolymerScalarPhaseClock
open Lean.Grind

def sumR {ι : Type} : List ι → (ι → Rat) → Rat
  | [], _ => 0
  | x::xs, f => f x + sumR xs f

theorem sumLinear {ι : Type} (xs : List ι) (a b : Rat) (f g : ι→Rat) :
    sumR xs (fun x => a*f x+b*g x)=a*sumR xs f+b*sumR xs g := by
  induction xs with
  | nil => simp only [sumR]; grind
  | cons x xs ih => simp only [sumR,ih]; grind

theorem orthogonalSplit {ι : Type} (xs : List ι) (fine : ι → Bool) (f : ι→Rat) :
    sumR (xs.filter fine) f + sumR (xs.filter (fun i => !(fine i))) f =
      sumR xs f := by
  induction xs with
  | nil => simp only [List.filter_nil, sumR]; grind
  | cons x xs ih =>
    cases hx : fine x <;> simp [List.filter,hx,sumR] at * <;> grind

/-- Exact inner-product sum through the two refined bins; using the
same result on real and imaginary parts gives the complex version. -/
theorem splitGram {ι : Type} (xs : List ι) (fine : ι→Bool) (w f g : ι→Rat) :
    sumR (xs.filter fine) (fun i => w i*f i*g i) +
    sumR (xs.filter (fun i => !(fine i))) (fun i => w i*f i*g i) =
    sumR xs (fun i => w i*f i*g i) := by
  exact orthogonalSplit xs fine _

theorem errorSq (d r : Rat) (h1 : -d≤2*r) (h2 : 2*r≤d) :
    4*r^2≤d^2 := by
  have ha : 0≤d-2*r := by grind
  have hb : 0≤d+2*r := by grind
  have ht := OrderedRing.mul_nonneg ha hb
  grind

theorem weightedResidual {ι : Type} (xs : List ι) (d : Rat) (w r : ι→Rat)
    (hw : ∀ i, 0≤w i) (hl : ∀ i, -d≤2*r i) (hu : ∀ i, 2*r i≤d) :
    4*sumR xs (fun i => w i*(r i)^2) ≤ d^2*sumR xs w := by
  induction xs with
  | nil => simp only [sumR]; grind
  | cons x xs ih =>
    have h0 := errorSq d (r x) (hl x) (hu x)
    have h1 := OrderedRing.mul_nonneg (hw x) (show 0≤d^2-4*(r x)^2 by grind)
    simp only [sumR]
    grind

/-- A true polymer momentum translation carries exactly the midpoint
difference between a parent and its two child spectral bins. -/
theorem dyadicMidpoints (a d : Rat) :
    a+d/2-d/4=a+d/4 ∧ a+d/2+d/4=a+3*d/4 := by
  constructor <;> grind

/-- Within a fixed energy bin, the charge error in a clock-indexed
transition operator changes only by the two within-bin errors. -/
theorem relationalTransition (en em pn pm : Rat) :
    (pn-pm)-(en-em)=(pn-en)-(pm-em) := by grind

end LQG.Geometry.ALMPolymerScalarPhaseClock
