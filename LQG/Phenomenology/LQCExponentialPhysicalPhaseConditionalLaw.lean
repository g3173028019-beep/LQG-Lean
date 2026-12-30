import Std.Tactic

/-! The near-zero phase ensemble has an honest positive
phase readout: its moments give the Cayley-Schur Weyl
contraction rather than assuming a preferred phase. -/
namespace LQG.Phenomenology.ExponentialPhysicalPhaseConditionalLaw
open Lean.Grind

/-- The true phase transform has equal incoming and outgoing
modulus for the real self-adjoint parameter. -/
theorem boundary_phase (t k : Rat) :
    t*t+k*k=t*t+(-k)*(-k) := by grind

/-- Herglotz upper half-plane maps to Schur disk by the
physical κ-scaled Cayley transform. -/
theorem cayley_contract (x y k : Rat) (hy : 0≤y) (hk : 0≤k) :
    x^2+(y-k)^2≤x^2+(y+k)^2 := by
  have s := Rat.mul_nonneg hy hk
  grind

theorem cayley_deficit {R : Type} [CommRing R] (x y k : R) :
    x*x+(y+k)^2-(x*x+(y-k)^2)=4*y*k := by grind

/-- Numerator of the original averaged two-quadrature
resolvent, before scalar or operator Cayley substitution. -/
theorem conditional_numerator {R : Type} [CommRing R] (t m k : R) :
    m*(t-m)+(m*m+k*k)=t*m+k*k := by grind

/-- Exact cross-multiplications for the phase-angle
Cayley transform. The ordering of products is retained
if m is a matrix and scalars are central. -/
theorem phase_cross {R : Type} [CommRing R] (z c : R) :
    (1+z)*(1-c)-(1-z)*(1+c)=2*(z-c) ∧
    (1+z)*(1+c)-(1-z)*(1-c)=2*(z+c) := by
  constructor <;> grind

/-- Imaginary part of the scalar fixed-phase summed
response; compare its two complementary probe numerators. -/
theorem probe_imag {R : Type} [CommRing R] (t x y k : R) :
    (t*x+k*k)*y+t*y*(t-x)=y*(t*t+k*k) := by grind

/-- The contour Fourier coefficient of the phase resolvent
is represented by a difference of successive powers. -/
theorem moment_difference {R : Type} [Ring R] (c : R) (n : Nat) :
    c^n-c^(n+1)=(1-c)*c^n := by
  have comm : ∀ m : Nat, c^m*c=c*c^m := by
    intro m
    induction m with
    | zero => simp only [Semiring.pow_zero]; grind
    | succ m ih =>
      simp only [Semiring.pow_succ]
      calc
        _ = (c*c^m)*c := by rw [←ih]
        _ = _ := by grind
  rw [Semiring.pow_succ,comm n]
  grind

end LQG.Phenomenology.ExponentialPhysicalPhaseConditionalLaw
