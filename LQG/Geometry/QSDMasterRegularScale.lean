import LQG.Geometry.CliffordGraspPolynomial

/- The two noncommuting-sided increments in the physical variation of [V,H_E],
and the actual equal-four-spin interior Heron bond. The rank/analytic claims
in the companion note do not follow merely from these polynomial identities. -/
namespace LQG.Geometry.QSDMasterRegularScale
open Lean.Grind
open LQG.Geometry.CliffordGraspPolynomial
variable {X R : Type} [CommRing R]
abbrev A := Op X R
def raised (vout e vin : Op X R) (f : W X R) := sub (vout.run (e.run f)) (e.run (vin.run f))
def inc (vout vin dvout dvin e de : Op X R) (f : W X R) : W X R :=
  sub (sub (tsum vout dvout (tsum e de f)) (tsum e de (tsum vin dvin f)))
      (raised vout e vin f)
theorem add_spinor (vout vin dvout dvin e de : Op X R) (f : W X R) :
 inc vout vin dvout dvin e de f =
 add (raised dvout e dvin f) (add (raised vout de vin f) (raised dvout de dvin f)) := by
 funext x
 simp only [inc,raised,tsum,plus,sub,add]
 grind

/-- Numerator of the true squared middle bond in 4Q: j^4 ((2j+1)^2-j^2)^2.
Comparing to (3 j^3/2)^2 after the common denominator is cleared. -/
theorem bond_slack (j : R) :
 4*j^4*((2*j+1)^2-j^2)^2 - 9*j^6*(4*j^2-1) =
 j^4*(96*j^3+97*j^2+32*j+4) := by grind
/-- Quarter-power exponents in units of 1/4: V_old ~ k^6/4, outer sqrt(V) ~ k^3/4,
one discrete derivative ~ k^-4/4; two nested factors after their separate cancellations ~k^0. -/
theorem exponents : (6: Int)-4=2 ∧ (3:Int)-4 = -1 ∧
 (6+2:Int)-4-4=0 ∧ (0+0+3:Int)-4= -1 ∧
 ((-1)+(-1)+(-1):Int)-(-1)= -2 := by decide
#print axioms add_spinor
#print axioms bond_slack
#print axioms exponents
end LQG.Geometry.QSDMasterRegularScale
