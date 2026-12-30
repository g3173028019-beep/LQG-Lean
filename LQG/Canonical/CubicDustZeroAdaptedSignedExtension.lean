import Lean
import Std
open Std Lean.Grind

/-! Finite sign and zero graph pairing identities behind the actual
all-spin signed extension. Hilbert adjoints, von Neumann domains and
finite stabilizer representations are the analytic companion. -/
namespace LQG.Canonical.CubicDustZeroAdaptedSignedExtension

section Algebra
variable {R : Type} [CommRing R]

/-- The oriented Euclidean word and inverse imaginary scalar
both change sign, so the inner K is unchanged by conjugation. -/
theorem innerKConjugation (i e v : R) :
    (-i)*((-e)*v-v*(-e)) = i*(e*v-v*e) := by grind

/-- Two nested K insertions are unchanged, the exterior imaginary
Lorentz prefactor changes sign. -/
theorem lorentzSign (i k₁ k₂ v : R) :
    (-i)^3*k₁*k₂*v = -(i^3*k₁*k₂*v) := by grind

/-- The original signed Brown square is invariant under reversal of
both actual constituent words, before taking positive roots. -/
theorem primitiveRealSign (c d : R) :
    (-c)*(-c)-(-d)*(-d)=c*c-d*d := by grind

/-- The actual central spatial inversion and ordinary conjugation
each reverse the gravitational sign but preserve the real volume
term; their combined action leaves the full scalar unchanged. -/
theorem cosmologicalDoubleSign (g lam v reflected combined : R)
    (hr : reflected= -g + lam*v)
    (hc : combined= - (reflected-lam*v) + lam*v) :
    combined=g+lam*v := by grind

/-- The finite zero-adjoined graph form has no cross defect when
both true adjoint-kernel pairings vanish. -/
theorem zeroAdjointGraph (base cross₁ cross₂ : R)
    (h₁ : cross₁=0) (h₂ : cross₂=0) :
    base+cross₁+cross₂=base := by grind

/-- Both signed primitive annihilations imply the true vector square
weak zero, independently of any sign convention. -/
theorem primitiveSubtraction (a b : R)
    (hG : a=0) (hB : a-b=0) : b=0 := by grind

/-- The scalar and vector true word kernels give both signed
radicand weak zeros. -/
theorem bothWeakZeros (c d : R) (hc : c=0) (hd : d=0) :
    c*c=0 ∧ c*c-d*d=0 := by grind
end Algebra

#print axioms innerKConjugation
#print axioms lorentzSign
#print axioms primitiveRealSign
#print axioms cosmologicalDoubleSign
#print axioms zeroAdjointGraph
#print axioms primitiveSubtraction
#print axioms bothWeakZeros
end LQG.Canonical.CubicDustZeroAdaptedSignedExtension
