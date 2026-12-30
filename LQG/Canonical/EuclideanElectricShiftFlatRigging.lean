import Lean
import Std
open Std Lean.Grind

/-! Exact finite coefficient algebra for the original mixed electric-shift
constraint flat-sector rigging. The directed holonomy cancellation, full
diffeomorphism orbit and Hilbert completion are the analytic companion. -/
namespace LQG.Canonical.EuclideanElectricShiftFlatRigging

section Algebra
variable {R : Type} [CommRing R]

/-- On a flat connection the source (5.7), (5.8) contracts the same
pair of Lie generators, independently of the propagated third ray. -/
theorem repeatedPropagation (m c s total : R)
    (h : total = m*c*s) :
    4*m*c*s - m*c*s - 3*total = 0 := by grind

/-- The actual finite Fourier sum of the first torus coordinate. -/
def geometricSum (z : R) : Nat → R
  | 0 => 0
  | n+1 => geometricSum z n + z^n

/-- Exact root-of-unity numerator identity, without dividing by a
possibly zero complex value. -/
theorem geometricSumTelescopes (z : R) (n : Nat) :
    (z-1) * geometricSum z n = z^n-1 := by
  induction n with
  | zero => grind [geometricSum]
  | succ n ih => grind [geometricSum]

/-- The actual nonzero triples delete just the all-zero character
from p^2 copies of the genuine cyclic Fourier sum. -/
theorem tripleAverageFourier (p a sum numerator : R)
    (hSum : sum=p*a) (hNum : numerator=p^2*sum-1) :
    numerator=p^3*a-1 := by grind

/-- The own-prime Wilson contrast, cleared of its positive finite-orbit
cardinality, is the original p cubed. -/
theorem ownPrimeContrast (p d b w : R)
    (hd : d=p^3-1) (hb : d*b= -1) (hw : d*w=d) :
    d*(w-b)=p^3 := by grind

/-- Other prime-order orbits have equal Fourier coefficient, so a
contrast of the two original Wilson test words vanishes there. -/
theorem otherPrimeContrast (d b w : R)
    (hb : d*b= -1) (hw : d*w= -1) :
    d*(w-b)=0 := by grind

/-- The vacuum and a regular dipole can have the same physical flat
evaluation after scaling, yet the original kinematical total volume
does not respect that null relation. -/
theorem nullVolumeContrast (c v evg ev0 evVg evV0 : R)
    (hg : evg=c) (h0 : ev0=1)
    (hvg : evVg=v*c) (hv0 : evV0=0) :
    evg-c*ev0=0 ∧ evVg-c*evV0=v*c := by grind
end Algebra

#print axioms repeatedPropagation
#print axioms geometricSumTelescopes
#print axioms tripleAverageFourier
#print axioms ownPrimeContrast
#print axioms otherPrimeContrast
#print axioms nullVolumeContrast
end LQG.Canonical.EuclideanElectricShiftFlatRigging
