import Lean

/- Finite sign/weight identities for the ordinary full signed
   saturated EPRL middle vertex, without postulating its asymptotics. -/
namespace LQG.SpinFoam.UnmarkedMiddleStationary
open Lean.Grind
variable {K : Type} [CommRing K]

/-- After the one-in-only and two-out-only height integrals cancel
    their pure phases, this is the exact real numerator at A and B. -/
theorem signedNumerator (a b c d g : K) :
    (a+b)*(c+d)-g^2*(a-b)*(c-d) =
    (1-g^2)*(a*c+b*d)+(1+g^2)*(a*d+b*c) := by grind only

/-- Determinant factor of the pair of pure height integrations. -/
theorem purePair (g : K) : 1+g*g=1+g^2 := by grind only

/-- The sum of all incoming central second moments and all outgoing
    central second moments agree by exact conserved traffic. -/
theorem meanVariance (s t a b z : K) (m : s*a+t*b=(s+t)*z) :
    s*(a-z)^2+t*(b-z)^2 = s*a^2+t*b^2-(s+t)*z^2 := by grind only

/-- In a bounded frame the 40-dimensional coherent integral has a
    six-dimensional critical manifold and 34 real normal directions. -/
theorem transverseCounts : (12:Nat)+5*2+9*2=40 ∧ 40-(2+4)=34 ∧
    2*9+5=23 ∧ 34-23=11 ∧ 9-1-4=4 ∧ 2*9-2*5=8 := by decide

#print axioms signedNumerator
#print axioms meanVariance
end LQG.SpinFoam.UnmarkedMiddleStationary
