import Lean

/- Exact finite identities in the Fourier attenuation of the two
   physical vacuum spokes of an extremal angular-momentum wire. -/
namespace LQG.SpinFoam.VacuumAzimuthTransmission
open Lean.Grind
variable {K : Type} [CommRing K]

/-- The signed axial rapidity difference has cosh=(1-uv)/(s_u s_v).
    This identity distinguishes a true latitude gap from a merely
    different azimuth on the same orbit. -/
theorem latitudeDiscriminant (u v : K) :
    (1-u*v)^2-(1-u^2)*(1-v^2)=(u-v)^2 := by grind only

/-- Reversing the unchanged minority face makes its gap the sum of
    measured polar rapidities, NOT their ordinary unsigned difference. -/
theorem flippedLatitude (u v : K) :
    (1+u*v)^2-(1-u^2)*(1-v^2)=(u+v)^2 := by grind only

/-- Fourier transport of the exact scalar resolvent away from mode zero,
    with characteristic root q and twice-cosh coefficient x. -/
theorem harmonicRecurrence (x q a : K) (h : x*q=1+q^2) :
    x*(a*q)=a+(a*q)*q := by grind only

theorem unitCircleDenominator (q c : K) :
    1-2*q*c+q^2=(1-q)^2+2*q*(1-c) := by grind only

/-- Polar half-angle map of a true imaginary axial rotation. The odds
    of one flipped spin are multiplied by q^2. If this q is the
    true gap to the next satellite the readout has its polar odds. -/
theorem tiltedOdds (a b q u v : K) (h : b*q^2*v=a*u) :
    (a+b*q^2)*u=b*q^2*(u+v) := by grind only

/-- At R=3 log J, one large harmonic |K|~J replaces the first
    logarithm 6 log J with 5 log J, not both spectator logarithms. -/
theorem twoLogs (a : Int) : 2*(3*a)-a=5*a := by omega

#print axioms latitudeDiscriminant
#print axioms harmonicRecurrence
end LQG.SpinFoam.VacuumAzimuthTransmission
