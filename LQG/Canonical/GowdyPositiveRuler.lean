import Std

/-! Finite exact algebra for the vacuum distribution of a reduced, positive
longitudinal Gowdy ruler between two strictly positive clocks. The asymptotic
Hankel expansion, compound Poisson law and domain assertions are analytic. -/
namespace LQG.Canonical.GowdyPositiveRuler

def squareSecond (a b : Rat) : Rat := 2*b-a^2

/-- Squaring 1+i a/x+b/x², including the relative i of H₁/H₀.
The linear terms cancel in the time-integrated primitive, but the
second order terms do not. -/
theorem primitiveCancellation :
    2*((1/8 : Rat)-(-3/8))=1 ∧
    squareSecond (1/8) (-9/128)-squareSecond (-3/8) (15/128) = -1/4 ∧
    -((1/8 : Rat)+(-3/8))=1/4 ∧
    (-1/4 : Rat)-1/4 = -1/2 := by decide +kernel

/-- Difference between the two endpoint phasors. U,V are inverse
endpoint clocks. This positivity mechanism does not use equidistribution. -/
theorem endpointEnvelope (u v c s : Rat) (hc : c^2+s^2=1) :
    (u-v*c)^2+(v*s)^2=(u-v)^2+2*u*v*(1-c) := by
  calc
    (u-v*c)^2+(v*s)^2 = u^2-2*u*v*c+v^2*(c^2+s^2) := by grind
    _ = (u-v)^2+2*u*v*(1-c) := by rw [hc]; grind

def geom (z : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => 1+z*geom z n

/-- Finite angular cutoff does not mean finite occupations: the one-mode
moment series still extends to arbitrarily large pair occupation. -/
theorem occupationGenerating (z : Rat) (n : Nat) :
    (1-z)*geom z n=1-z^n := by
  induction n with
  | zero => simp [geom]; grind
  | succ n ih =>
    calc
      (1-z)*geom z (n+1)=(1-z)+z*((1-z)*geom z n) := by
        simp only [geom]; grind
      _ = 1-z^(n+1) := by rw [ih, Lean.Grind.Semiring.pow_succ]; grind

/-- The tail coefficient after a unit normalization: rate denominator
64 and sum of n^-4 gives 1/3, while the jump slope contributes 2³. -/
theorem tailPrefactor :
    (2:Rat)^3/(64*3)=1/24 ∧ (4:Rat)*4/2=8 ∧ (4:Rat)*3=12 := by
  decide +kernel

#print axioms endpointEnvelope
#print axioms occupationGenerating
end LQG.Canonical.GowdyPositiveRuler
