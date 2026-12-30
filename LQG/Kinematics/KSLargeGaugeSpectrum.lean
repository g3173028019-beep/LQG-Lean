import Std.Tactic

/-! Twisted deck action after small-gauge averaging in the KS
rank-one winding sector; exact, nontrivial normal characters. -/
namespace LQG.Kinematics.KS.LargeGaugeSpectrum
open Lean.Grind
variable {R : Type} [CommRing R]

def weight (s : R) : Nat → R
  | 0 => 1
  | n+1 => s*weight s n

theorem orbit_recursion (u : Nat → R) (s : R)
    (hu : ∀ n, u (n+1)=s*u n) (n : Nat) :
    u n=weight s n*u 0 := by
  induction n with
  | zero => simp [weight] <;> grind
  | succ n ih =>
    rw [hu n, ih]
    simp only [weight]
    grind

theorem cycle_character (u : Nat → R) (s w : R) (p : Nat)
    (hu : ∀ n, u (n+1)=s*u n) (hc : u p=w*u 0) :
    weight s p*u 0=w*u 0 := by rw [← orbit_recursion u s hu p, hc]

/-- The degree-one hedgehog with b=π/2 has a two-sheet deck
orbit: winding once exchanges sheets, winding twice gives -1. -/
def step (v : R × R) : R × R := (-v.2,v.1)
theorem winding_twice (v : R × R) : step (step v)=(-v.1,-v.2) := rfl

theorem real_rotation (v : R × R) :
    (step v).1^2+(step v).2^2=v.1^2+v.2^2 := by
  simp only [step]
  grind

theorem complex_branches (i : R) (h : i*i= -1) :
    step ((1:R),-i)=(i*1,i*(-i)) ∧
    step ((1:R),i)=((-i)*1,(-i)*i) := by
  simp only [step, Prod.mk.injEq]
  grind

end LQG.Kinematics.KS.LargeGaugeSpectrum
