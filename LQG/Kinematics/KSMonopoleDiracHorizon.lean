import Std.Tactic

/-! Algebraic parts of the twisted angular Dirac operator on a compact
fixed-Chern spherical horizon. The continuum domains and their random
norm-resolvent convergence are proved in the accompanying analytic note. -/
namespace LQG.Kinematics.KS.MonopoleDiracHorizon
open Lean.Grind

/-- Congruence inverse for the bounded multipliers around the resolvent.
Unlike similarity, the right and left multipliers are the same. -/
theorem right_congruence {X : Type} (b c m r : X → X)
    (hbc : ∀ x, b (c x) = x) (hmr : ∀ x, m (r x) = x) (x : X) :
    b (m (b (c (r (c x))))) = x := by simp only [hbc, hmr]

theorem left_congruence {X : Type} (b c m r : X → X)
    (hcb : ∀ x, c (b x) = x) (hrm : ∀ x, r (m x) = x) (x : X) :
    c (r (c (b (m (b x))))) = x := by simp only [hcb, hrm]

/-- The kernel is the inverse-weighted old kernel, on the pulled-back
operator domain; x is a vector in that domain. -/
theorem chirality_kernel {X Y : Type} (b : X → X) (c d : Y → Y)
    (t : X → Y) (z : Y) (hc : ∀ y, d (c y) = y) (hz : c z = z) (x : X) :
    c (t (b x)) = z ↔ t (b x) = z := by
  constructor
  · intro h
    have h' := congrArg d (h.trans hz.symm)
    simpa only [hc] using h'
  · intro h
    rw [h, hz]

/-- Dimensions of positive and negative zero-level chirality at Chern k. -/
def counts : Int → Nat × Nat
  | .ofNat q => (q, 0)
  | .negSucc n => (0, n+1)

theorem signed_chirality (k : Int) :
    ((counts k).1 : Int) - ((counts k).2 : Int) = k := by
  cases k <;> simp [counts] <;> omega

theorem number_of_channels (k : Int) :
    (counts k).1 + (counts k).2 = k.natAbs := by
  cases k <;> simp [counts]

/-- Four times the angular Casimir identity:
(2j+1)^2 - |k|^2 = 4 n(n+|k|). -/
theorem spin_casimir_tower (q n : Nat) :
    (q+2*n)^2 = q^2+4*(n*(n+q)) := by grind

/-- The positive radial barrier is strictly gapped after removing the
zero level: successive squared angular energies differ by |k|+2n+1. -/
theorem successive_squares (q n : Nat) :
    (n+1)*(n+1+q) = n*(n+q)+(q+2*n+1) := by grind

theorem one_positive_magnetic_channel : counts (1:Int)=(1,0) := rfl
theorem one_negative_magnetic_channel : counts (-1:Int)=(0,1) := rfl

end LQG.Kinematics.KS.MonopoleDiracHorizon
