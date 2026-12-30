import Lean

/- Algebra of the true directed middle graph at the fluctuation scale.
   No continuum-limit formula or oscillatory integral is a Lean axiom. -/
namespace LQG.SpinFoam.MiddleCelestialFringe
open Lean.Grind
variable {K : Type} [CommRing K]

/-- J-K commutator after subtracting the strong common compact rotation. -/
theorem centeredLittleGroup (g : K) : g^2-1-2*g*g = -(1+g^2) := by grind only

/-- A calibrated covariance with its three diagonal entries equal has
    the same transverse energy for every unit analyzer. -/
theorem isotropicTransverse (s x y z : K) (unit : x^2+y^2+z^2=1) :
    3*s - (s*x^2+s*y^2+s*z^2)=2*s := by grind only

/-- The 2-form signal survives the nonsingular change of two physical
    vertex-coordinate pulses used to whiten the symmetric covariance. -/
theorem crossUnderBasis (p q r s x y u v : K) :
    (p*x+q*y)*(r*u+s*v)-(r*x+s*y)*(p*u+q*v) =
      (p*s-r*q)*(x*v-y*u) := by grind only

/-- The directed graph closed current cancels sensitivity to a
    simultaneous translation of all boost kicks. -/
theorem translatePair (a b A B c d : K) :
    (a+c)*(B+d)-(b+d)*(A+c)-(a*B-b*A) =
    d*(a-A)+c*(B-b) := by grind only

/-- Four independent H3 normal balls, each of width J^-1/2; combine
    their volume with the true d_W/sqrt(product d_v) scale. -/
theorem halfPowers : (4:Nat)*3+3=15 := by decide

#print axioms centeredLittleGroup
#print axioms isotropicTransverse
end LQG.SpinFoam.MiddleCelestialFringe
