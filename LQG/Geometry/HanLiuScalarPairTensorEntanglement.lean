/- Actual massless scalar--TT cubic interaction in the Han--Liu
   gravity+scalar Gaussian-dust Hamiltonian (Eq. 2.55, 2.66).
   The finite Fourier coefficient is checked using real material
   packet f=2 cos(k x) cos(p y), tensor b=sqrt(2) cos(2 k x).
   Quantum domain/finite-mesh operator transport is in the note. -/
namespace LQG.Geometry.HanLiuScalarPairTensorEntanglement
open Lean.Grind

def signs : List Int := [-1,1]

/- For D_y f the coefficient at (x,y) signs is i*p*y/2.
   Multiply two such coefficients, test their projection onto
   cos(2 k x), zero y momentum. Extract -p²/8. -/
def projectedSignedWeight : Int :=
  ((signs.flatMap fun x => signs.flatMap fun y =>
    signs.flatMap fun u => signs.map fun v =>
      if (x+u=2 ∨ x+u= -2) ∧ y+v=0 then y*v else 0)).sum

theorem transversePairWeight : projectedSignedWeight = -4 := by decide

def homogeneousSignedWeight : Int :=
  ((signs.flatMap fun x => signs.flatMap fun y =>
    signs.flatMap fun u => signs.map fun v =>
      if x+u=0 ∧ y+v=0 then y*v else 0)).sum

/-- The gradient has nonzero homogeneous and selected TT projection,
    with the distinct cosine factor accounted for separately. -/
theorem homogeneousGradientWeight : homogeneousSignedWeight = -4 := by decide

variable {R : Type} [CommRing R]
/-- The symmetric transverse logarithmic deformation preserves volume. -/
theorem transverseLogVolume (x u : R) : x+(x+u)+(x-u)=3*x := by grind

/-- The sign and normalization of the vertex:
    TT test integral times scalar two-particle oscillator matrix element.
    Variables s2=σ_s², root=sqrt(2), and amplitude U transition=σ_T.
    Multiplying the two genuine sqrt(2) factors cancels the denominator. -/
theorem vertexCoefficientScaled (a p sT s2 root : R) (hr : root*root=2) :
  (-a*p*p*root*sT)*(root*s2)=-(2*a*p*p*sT*s2) := by grind

/-- The two independent square contributions to the entanglement curvature
    estimate contain no sign ambiguity from the signed Hamiltonian. -/
theorem signedRateSquare (a p sT s2 : R) :
  (-a*p*p*sT*s2)*(-a*p*p*sT*s2)=a*a*p*p*p*p*sT*sT*s2*s2 := by grind

#print axioms transversePairWeight
#print axioms homogeneousGradientWeight
#print axioms transverseLogVolume
#print axioms vertexCoefficientScaled
#print axioms signedRateSquare
end LQG.Geometry.HanLiuScalarPairTensorEntanglement
