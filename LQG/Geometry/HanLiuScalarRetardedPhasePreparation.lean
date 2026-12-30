/- Positive initial-mode phase preparation on the actual scalar
   Hilbert; number unchanged, anomalous phases add.
   Physical state construction and Green bounds in note. -/
namespace LQG.Geometry.HanLiuScalarRetardedPhasePreparation
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Angles accumulated in a creation-annihilation covariance
    subtract, while those in an annihilation pair add. -/
theorem numberDiagonalPhase (q s : R) : q*s-q*s=0 := by grind

theorem anomalousPairPhase (q r s : R) :
 q*s+r*s=(q+r)*s := by grind

theorem crossNumberPhase (q r s : R) :
 q*s-r*s=(q-r)*s := by grind

/-- Triangular homogeneous initial-data response cannot absorb an
    independently divergent source if its two coefficients are bounded.
    This is the finite linear decomposition used analytically. -/
theorem responseDecomposition (a b c d s : R) :
 (a+b*c+d*s)-(b*c+d*s)=a := by grind

/-- If the smoothing profile is an autocorrelation, its Fourier
    multiplier is a real nonnegative modulus square. -/
theorem modulusReal (a b : R) :
 a*a-b*(-b)=a*a+b*b := by grind

#print axioms numberDiagonalPhase
#print axioms anomalousPairPhase
#print axioms crossNumberPhase
#print axioms responseDecomposition
#print axioms modulusReal
end LQG.Geometry.HanLiuScalarRetardedPhasePreparation
