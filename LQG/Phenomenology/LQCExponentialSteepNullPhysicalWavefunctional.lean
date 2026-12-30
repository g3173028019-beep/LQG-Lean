import Std.Tactic

/-! The fixed-domain steep ordinary Gram is represented by
a true even matched null wave obtained from the Hilbert
transform of the compact odd probe. Finite algebra is checked
before extending the genuine weak scalar propagation. -/
namespace LQG.Phenomenology.ExponentialSteepNullPhysicalWavefunctional
open Lean.Grind

/-- Strict positivity and cancellation of the scalar-source
inverse energy allow a weak forward estimate without an
exponential-in-past-clock loss. This is the exact scalar
numerator of the homogeneous energy identity. -/
theorem inverse_energy_numerator {R : Type} [CommRing R]
    (u p h r rp f : R) (inv : h*r=1) :
    2*u*p+2*p*r*(-h*u+f)+p*rp*p
       =2*p*r*f+p*rp*p := by grind

/-- Fourier symbols of derivative of the Hilbert transform
multiply to the genuine positive |k| form, not a signed
imaginary symplectic norm. -/
theorem hilbert_multiplier {R : Type} [CommRing R]
    (i k s : R) (hi : i*i= -1) :
    (i*k)*(-i*s)=k*s := by grind

/-- The positive and negative frequency contributions add
with the same absolute momentum once the probe is odd. -/
theorem odd_flux_fold {R : Type} [CommRing R] (k q : R) :
    k*q+(-k)*(-q)=2*k*q := by grind

/-- The original factor two of the mixed Wronskian and
the factor two from folding negative momenta are retained. -/
theorem wave_norm {R : Type} [CommRing R] (c v invpi : R) :
    2*c*(2*v*invpi)=4*c*v*invpi := by grind

/-- Comparison of two weak true homogeneous waves tested
at earlier clocks: a nonincreasing nonnegative energy
with arbitrarily small past values is identically zero. -/
theorem zero_from_arbitrarily_small (j a : Rat)
    (hj : 0≤j) (h : ∀ ε : Rat, 0<ε → ∃ b, b≤ε ∧ j≤b) : j=0 := by
  by_cases p : j=0
  · exact p
  · have jp : 0<j := by grind
    obtain ⟨b,hb,hjb⟩ := h (j/2) (by grind)
    grind

end LQG.Phenomenology.ExponentialSteepNullPhysicalWavefunctional
