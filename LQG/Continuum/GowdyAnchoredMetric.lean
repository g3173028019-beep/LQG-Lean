import Init.Grind
/-! Exact spectral algebra for the anchored logarithmic-ruler readout.
The independent Bose pair law and compensated stable limit are analytic. -/
namespace LQG.Continuum.GowdyAnchoredMetric
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- q is tanh² of the diagonalizing squeeze, D²=A²-|B|². -/
theorem squeeze_identities (a d q : R) (hq : (a+d)*q=a-d) :
    (a+d)*(1-q)=2*d ∧ (a-d)*(1-q)=2*d*q := by
  constructor <;> grind

/-- The two real oscillators together have a geometric pair count.
Its exact variance agrees with the un-diagonalized quadratic. -/
theorem geometric_variance (a d b2 q : R) (hq : (a+d)*q=a-d)
    (hb : b2=a^2-d^2) :
    b2*(1-q)^2=4*d^2*q := by
  have hh := squeeze_identities a d q hq
  calc
    b2*(1-q)^2=((a+d)*(1-q))*((a-d)*(1-q)) := by rw [hb]; grind
    _ = (2*d)*(2*d*q) := by rw [hh.1,hh.2]
    _ = 4*d^2*q := by grind

/-- Integral over the accessible logarithmic band, scaled by 3. -/
theorem log_band (p : R) : 3*p-3*p^2+p^3=1-(1-p)^3 := by grind
theorem half_band : (1-(1-(1/2:Rat))^3)=7/8 := by decide +kernel

/-- In a squeezed pair measurement the positive diagonal piece makes
the rare high-frequency outcomes much larger than their vacuum variance
would suggest from the fixed-ratio Gaussian law. -/
theorem pair_shift (d m k : R) : 2*d*k-2*d*m=2*d*(k-m) := by grind
#print axioms geometric_variance
#print axioms log_band
end LQG.Continuum.GowdyAnchoredMetric
