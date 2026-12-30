import Lean

/- Finite algebra for the ideal-normal, no-rapidity-cutoff argument.
   This does not postulate a positive contribution from any EPRL sector. -/
namespace LQG.SpinFoam.IdealColumnTransmission
open Lean.Grind

variable {K : Type} [CommRing K]
/-- Common conformal scale in an inactive cell. Distinct absolute polar
    cosines cannot share a nonzero signed sinh-boost shift. -/
theorem equalScaleCross (w t x y : K)
    (h : w+t*x=w+t*y) : t*(x-y)=0 := by grind only

theorem ambiguityClearing (A B C s t : K)
    (hx : s*t=C) (hy : t*t=A*B) :
    (1+s*t)^2=1+2*C+s^2*(A*B) := by grind only

theorem schurGramMinor (g d e x y z : K) :
    (g*d-x^2)*(g*e-y^2)-(g*z-x*y)^2 =
    g*(g*d*e+2*x*y*z-g*z^2-d*y^2-e*x^2) := by grind only

/-- An arbitrary sum of nonnegative radial labels outside one active
    step bounds every accumulated change prior to that step. -/
def acc (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => acc f n+f n
theorem diffBound (m t : Nat → Nat)
    (u : ∀ n, m (n+1)≤m n+t n) (v : ∀ n, m n≤m (n+1)+t n) (k : Nat) :
    m k≤m 0+acc t k ∧ m 0≤m k+acc t k := by
  induction k with
  | zero => simp [acc]
  | succ n ih =>
    have h:=u n
    have g:=v n
    simp only [acc]
    omega

theorem incompatibleCommonRapidity (r : Nat) (h₁ : r>3) (h₂ : r<2) : False := by omega

#print axioms equalScaleCross
#print axioms schurGramMinor
end LQG.SpinFoam.IdealColumnTransmission
