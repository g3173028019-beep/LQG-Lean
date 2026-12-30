import Std

/-!
Exact algebra used in the finite-band position and momentum event bound
for the material-clock shear. The Gaussian integral, the finite Weyl
factorization, and the infinite-mode positive-energy theorem are the
analytical part, not claims of this file.
-/
namespace LQG.Canonical.CubicDustPositiveClockRuler

/-- Complete the square in the symmetric integral kernel of T T*. -/
theorem schurSquare (a b c x y : Rat) (hc : c*c = a*a-b*b) :
    (a+c)*((a+c)*y*y - 2*b*x*y + (a-c)*x*x) =
      ((a+c)*y-b*x)*((a+c)*y-b*x) := by grind

/-- The positive root gives the Schur eigenvalue's exact denominator:
a/b=1+2u² and c/b=2u sqrt(1+u²), for u=2 ħ sqrt(tv w). -/
theorem schurDenominator (a b c u r : Rat) (hr : r*r=1+u*u)
    (ha : a=b*(1+2*u*u)) (hc : c=2*b*u*r) :
    a+c=b*(r+u)*(r+u) := by grind

theorem reciprocalRoot (u r : Rat) (hr : r*r=1+u*u) :
    (r-u)*(r+u)=1 := by grind

/-- For orthogonal projections P and Q, p,q are their Born
probabilities. The two inputs here come from Cauchy-Schwarz and
Re <P x,Q x> <= ||PQ|| sqrt(p q). No joint event is posited. -/
theorem twoProjectorProbabilities (p q cross overlap : Rat)
    (hu : 0 ≤ overlap)
    (hCS : (p+q)*(p+q) ≤ p+q+2*cross)
    (hangle : 2*cross ≤ overlap*(p+q)) :
    p+q ≤ 1+overlap := by
  by_cases h : p+q ≤ 1+overlap
  · exact h
  have h1 : 0 < p+q := by grind
  have h2 : 0 < p+q-1-overlap := by grind
  have h3 := Lean.Grind.OrderedRing.mul_pos h1 h2
  grind

/-- Product lower bound for the finite bandwidth attenuation. -/
private def attenuation : List Rat → Rat
  | [] => 1
  | u :: us => (1+u)*attenuation us

theorem attenuationBound (us : List Rat)
    (h : ∀ u ∈ us, 0 ≤ u) : 1 + us.sum ≤ attenuation us := by
  induction us with
  | nil => simp [attenuation]; grind
  | cons u us ih =>
    have hu : 0 ≤ u := h u (by simp)
    have htail : ∀ x ∈ us, 0 ≤ x := fun x hx => h x (by simp [hx])
    have hsum : 0 ≤ us.sum := by
      clear ih
      induction us with
      | nil => simp
      | cons y ys iy =>
        have hy : 0 ≤ y := htail y (by simp)
        have hys : ∀ x ∈ ys, 0 ≤ x := fun x hx => htail x (by simp [hx])
        simp only [List.sum_cons]
        grind
    have hv := ih htail
    have hp := Lean.Grind.OrderedRing.mul_nonneg hu (show 0 ≤ attenuation us-1 by grind)
    simp only [List.sum_cons, attenuation]
    grind

/-- The log-critical power at d=3 for a material metric obtained
by one derivative of its displacement conjugate. -/
theorem marginalShell : (3:Int) + (1-4) = 0 := by decide

end LQG.Canonical.CubicDustPositiveClockRuler
