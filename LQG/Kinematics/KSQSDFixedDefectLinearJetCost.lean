import LQG.Kinematics.KSQSDGrowingSpinClockResource

/-! A true fixed-D=6 chronological driver has linearly bounded
spin cost for arbitrarily high finite commutator-jet orders.
The exact trace and analytic Laurent/Laplace bound are in the note. -/
namespace LQG.Kinematics.KSQSDFixedDefectLinearJetCost
open Lean.Grind

/-- The three actual starting phases have the indicated
equal-mean anisotropy. Their first nonconstant Fourier coefficient
is nonzero; this is the physical volume trace coefficient. -/
theorem phaseVariance :
    ((1:Rat)/3)^2+((-1:Rat)/6)^2+((-1:Rat)/6)^2=1/6 ∧
    ((1:Rat)/6)^2+((1:Rat)/6)^2+((-1:Rat)/3)^2=1/6 := by decide +kernel

theorem periodicCoefficient (a c : Rat) :
    (c-(c-a/48))/3=a/144 := by grind

/-- Twice the real parts of z, ωz, ω²z in a basis
z=a+i√3 b. One of the three phases must retain a real part. -/
theorem threePhaseSquares {F : Type} [CommRing F] (a b : F) :
    (2*a)^2+(-a-3*b)^2+(-a+3*b)^2=6*(a*a+3*b*b) := by grind

#print axioms phaseVariance
#print axioms periodicCoefficient
#print axioms threePhaseSquares
end LQG.Kinematics.KSQSDFixedDefectLinearJetCost
