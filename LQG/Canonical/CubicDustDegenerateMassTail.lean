import Std

namespace LQG.Canonical.CubicDustDegenerateMassTail

def signAlt : Nat → Rat
  | 0 => 1
  | n+1 => -signAlt n

def window (f : Nat → Rat) : Nat → Nat → Rat
  | 0, _ => 0
  | n+1, j => f j - window f n (j+1)

/-- Exact inverse to neighbor averaging on every odd periodic rod;
before closing the two endpoints the identity has one boundary term. -/
theorem neighborSum (f : Nat → Rat) (m j : Nat) :
    window f m j + window f m (j+1) =
    f j - signAlt m * f (j+m) := by
  induction m generalizing j with
  | zero => simp [window, signAlt]; grind
  | succ m ih =>
    have g := ih (j+1)
    have h : j+1+m = j+(m+1) := by omega
    rw [h] at g
    simp only [window, signAlt]
    grind

theorem oddSign (n : Nat) : signAlt (2*n+1) = -1 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have h : 2*(n+1)+1 = (2*n+1)+2 := by omega
    rw [h]
    change -(-signAlt (2*n+1)) = -1
    rw [ih] <;> decide +kernel

theorem oddInverse (f : Nat → Rat) (n j : Nat)
    (h : f (j+(2*n+1)) = f j) :
    window f (2*n+1) j + window f (2*n+1) (j+1) = 2*f j := by
  rw [neighborSum, oddSign, h]
  grind

/-- beta²=1, sin b=3/5, cos b=4/5 in the original diagonal
holonomy and two independent planar flux directions. -/
theorem positiveScalarResidue :
    ((3:Rat)/5)^2*(2*((4:Rat)/5)^2-1)/3=21/625 := by decide +kernel

theorem massNumerator (u : Rat) :
    ((21:Rat)/625)*(1+2*u)=21/625+(42/625)*u := by grind

end LQG.Canonical.CubicDustDegenerateMassTail
