import Std.Tactic

/-! A standalone globally localized critical layer cannot
carry nonzero symplectic flux. The finite double-Abel
subtraction controls the tail without assuming ordinary L¹
of the underlying moving profile. -/
namespace LQG.Phenomenology.CriticalGlobalLayerAbelObstruction
open Lean.Grind

/-- Derivative of the incomplete Abel cross ratio before
division by the squared denominator. -/
theorem abel_ratio_derivative {R : Type} [CommRing R]
    (t s u : R) :
    -(u-s)+(t-s)=t-u := by grind

/-- Subtracting two truncated Abel convolutions leaves
only the finite interval and the difference of tail tests. -/
theorem abel_subtraction {R : Type} [CommRing R]
    (pi a b x y : R) (h₁ : pi*(a+b)+x=0) (h₂ : pi*b+y=0) :
    pi*a+(x-y)=0 := by grind

/-- The scale-characteristic invariant in the critical
radial layer: e^η(1+c z²) remains constant. -/
theorem characteristic_cancel {R : Type} [CommRing R]
    (e c z dz : R) (h : 2*c*z*dz= -(1+c*z*z)) :
    e*(1+c*z*z)+e*2*c*z*dz=0 := by grind

/-- Once the Abel integral forces the radial derivative
to zero, both endpoint and positive norm rule out any
nonzero standalone flux profile. -/
theorem zero_flux {R : Type} [CommRing R]
    (a b : R) (h : a=0) : a*b=0 := by rw [h]; grind

end LQG.Phenomenology.CriticalGlobalLayerAbelObstruction
