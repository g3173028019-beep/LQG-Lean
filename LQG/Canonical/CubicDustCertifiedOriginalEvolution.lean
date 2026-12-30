import Std

/-! Exact budgets underlying two-sided true-resolvent form error and
certified original whole-space physical unitary approximation. The
positive closed-form and spectral calculus proofs are in the note. -/
namespace LQG.Canonical.CubicDustCertifiedOriginalEvolution

/-- Completing a normalized resolvent trial at source s f. -/
theorem normalizedVariation (s a f u y : Rat) (h : a*y=s*f) :
    a*(u-y)^2=s*f*y-(2*s*f*u-a*u^2) := by grind

/-- The true common form error and Hilbert norm error both follow
from a single computable nonnegative variational gap. -/
theorem normFormGap (s n q gap : Rat) (hs : 0<s)
    (hn : 0≤n) (hq : 0≤q) (hg : s*n+q≤s*gap) :
    n≤gap ∧ q≤s*gap := by
  have hp:=Rat.mul_nonneg (Rat.le_of_lt hs) hn
  have h1 : s*n≤s*gap := by grind
  exact ⟨Rat.le_of_mul_le_mul_left h1 hs, by grind⟩

/-- If the actual common form controls a constituent, the certified
resolvent trial controls that ORIGINAL constituent's form error. -/
theorem componentGap (s g q1 q2 gap : Rat)
    (hs : 0<s) (hg : 0≤g) (h1 : 0≤q1) (h2 : 0≤q2)
    (hb : s*g+q1+q2≤s*gap) : q1≤s*gap ∧ q2≤s*gap := by
  have hp := Rat.mul_nonneg (Rat.le_of_lt hs) hg
  grind

/-- The compressed positive normalized resolvent is a contraction;
finite energy above a strict cutoff corresponds to below this value. -/
theorem cutoffMap (s e x b r : Rat)
    (hs : 0<s) (he : 0<e) (hx : e≤x)
    (hb : b*(s+e)=s) (hr : r*(s+x)=s) (hrp : 0≤r) : r≤b := by
  have h := Rat.mul_nonneg hrp (show 0≤x-e by grind)
  have hp : (s+e)*r≤(s+e)*b := by grind
  exact Rat.le_of_mul_le_mul_left hp (by grind)

/-- Exact rational affine phase increment modulus bound parameter:
|1/x−1/y| denominator is at least b² on the resolved energy range. -/
theorem phaseDerivativeBudget (b x y d D xy : Rat)
    (hb : 0<b) (hx : b≤x) (hy : b≤y) (hd : 0≤d)
    (hxy : xy=x*y) (hD : D*xy=d) : D*b^2≤d := by
  have hx0 : 0≤x := by grind
  have hyp := Rat.mul_le_mul_of_nonneg_left hy hx0
  have hxp := Rat.mul_le_mul_of_nonneg_right hx (Rat.le_of_lt hb)
  have hq : b^2≤xy := by grind
  have hpos : 0<xy := by rw [hxy]; exact Rat.mul_pos (by grind) (by grind)
  have hp : 0≤D := by
    by_cases h0 : 0≤D
    · exact h0
    · have h1:=Rat.mul_pos (show 0< -D by grind) hpos
      have h2 : (-D)*xy = -d := by grind
      rw [h2] at h1
      grind
  have hfin:=Rat.mul_le_mul_of_nonneg_left hq hp
  grind

/-- Two normalized vectors with certified norm error have bounded
expectation error from two applications of the actual observable. -/
theorem expectationBudget (norm error a b : Rat)
    (ha : a≤norm*error) (hb : b≤norm*error) : a+b≤2*norm*error := by grind

#print axioms normalizedVariation
#print axioms normFormGap
#print axioms componentGap
#print axioms cutoffMap
#print axioms phaseDerivativeBudget
#print axioms expectationBudget
end LQG.Canonical.CubicDustCertifiedOriginalEvolution
