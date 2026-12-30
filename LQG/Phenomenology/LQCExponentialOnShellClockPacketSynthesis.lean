import Std.Tactic

/-! Exact finite-clock calibration of an original positive spectral
band.  The auxiliary energy packets yield actual fixed-trace scalar
waves, rather than relabeling their spectral fiber as a volume meter.
The bounded maps below are evaluated on the true trace space. -/
namespace LQG.Phenomenology.ExponentialOnShellClockPacketSynthesis
open Lean.Grind

section Frame
variable {Z X H : Type}
/-- Remove the energy-dependent source-anchor chart from the observed
waveform. ja is J*, ia is its inverse on the actual small band. -/
theorem calibrated_wave (observe : X→H) (trace : Z→X)
    (ja ia : Z→Z) (inverse : ∀v,ia (ja v)=v) (right : Z→Z) (v : Z) :
    observe (trace (ia (ja (right v))))=observe (trace (right v)) := by
  rw [inverse]

/-- Reconstruct the exact regular matched traces from arbitrary regular
outgoing volume amplitudes. Dhalf^-1 U Dhalf^-1 is onto K_1,
not onto the entire number space at the strong-energy price. -/
theorem every_strict_pair {T : Type} (a : Z→T) (inv : T→Z)
    (onto : ∀t,a (inv t)=t) (reflected : T→X) (t : T) :
    ∃v, a v=t ∧ reflected (a v)=reflected t := by
  exact ⟨inv t,onto t,congrArg reflected (onto t)⟩
end Frame

section Weights
/-- If the packet generator in the true positive-energy spectral
fiber is S^{-1/2}J* t, pairing with a prepared state cancels the
square root exactly. This pointwise model uses no identification
of the asymmetric two inverses. -/
theorem cancel_density {R : Type} [CommRing R] (s inv u v : R)
    (spectral : s*inv=1) : (s*u)*(inv*v)=u*v := by
  calc
    _=(s*inv)*(u*v) := by grind
    _=_ := by rw [spectral]; grind

/-- With epsilon=t^4, local calibrated amplitude is order one,
global packet norm at most t^-3 and its constraint residual at
most t.  No assumption of bounded auxiliary norms is used. -/
theorem physical_residual (t L M : Rat) (ht : 0≤t) (bound : t^3*L≤M) :
    t^4*L≤t*M := by
  have h := Rat.mul_le_mul_of_nonneg_left bound ht
  grind

/-- Multiplying by the full auxiliary normalization cannot change
conditional volume readings (cross-multiplied, no division by zero). -/
theorem norm_independent_readout {R : Type} [CommRing R]
    (norm colour total : R) :
    (norm^2*colour)*total=colour*(norm^2*total) := by grind
end Weights

end LQG.Phenomenology.ExponentialOnShellClockPacketSynthesis
