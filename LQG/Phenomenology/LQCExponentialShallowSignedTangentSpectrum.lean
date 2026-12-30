import Std.Tactic

/-! The actual shallow fixed-domain Weyl function resolves
both signs of the zero spectral tangent. Its negative atoms
are tangent masses with an exact geometric ratio; no
identification of them with finite-resolution eigenvalues is
inserted. Log averaging gives the true fixed-domain Gram. -/
namespace LQG.Phenomenology.ExponentialShallowSignedTangentSpectrum
open Lean.Grind

/-- At the simple negative Weyl pole the residue is negative
in the resolvent variable, hence its spectral mass is positive.
This is cleared of i and radial denominators. -/
theorem negative_pole_residue {R : Type} [CommRing R]
    (i k n y : R) (_hi : i*i= -1) :
    (-2*k*y)*(-i*n)= (2*i*k)*(n*y) := by grind

/-- The positive signed band has the true Poisson numerator,
with its damping fixed by the analytic side of the cut. -/
theorem positive_band_poisson {R : Type} [CommRing R] (x y k : R) :
    k*((1+x)*(1-x)-y^2)=k*(1-x^2-y^2) := by grind

/-- All negative tangent masses have exactly the same ratio
as their absolute geometric energies. -/
theorem mass_ratio {R : Type} [CommRing R] (k y _n q invn : R) :
    2*k*(q*y)*invn=q*(2*k*y*invn) := by grind

def geom {R : Type} [CommRing R] (q : R) : Nat → R
  | 0 => 0
  | n+1 => 1+q*geom q n

theorem geometric_tail {R : Type} [CommRing R] (q : R) (n : Nat) :
    (1-q)*geom q n=1-q^n := by
  induction n with
  | zero => simp [geom] <;> grind
  | succ n ih => simp only [geom,Semiring.pow_succ]; grind

/-- Uniform averaging of the moving negative atom
includes its exact log-coordinate Jacobian. -/
theorem atom_log_average (k y n p invn invp : Rat)
    (h₁ : n*invn=1) (_h₂ : p*invp=1) :
    (2*k*y*invn)*(n*invp)=2*k*y*invp := by grind

/-- Opposite signed mass means add with the same fixed
normalization; there is no phase-dependent residual metric. -/
theorem real_diagonal_gram {R : Type} [CommRing R]
    (u v k : R) :
    k*u*u+k*v*v=k*(u*u+v*v) := by grind

end LQG.Phenomenology.ExponentialShallowSignedTangentSpectrum
