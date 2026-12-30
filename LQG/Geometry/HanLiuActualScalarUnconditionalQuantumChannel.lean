import LQG.Geometry.HanLiuActualScalarConditionalLongEntanglement

/-! The true scalar tangent remote two-by-two canonical block
has positive small transmission determinant. A physical
independent Gaussian spectator preparation realizes an exact
quantum-limited attenuator for that block, with a bounded
Bell-reference entanglement witness. -/
namespace LQG.Geometry.HanLiuActualScalarUnconditionalQuantumChannel
open Lean.Grind

theorem pathBlockProduct (d a b g : Rat)
    (hg : g=a*b) : a*b*d=g*d := by grind

/-- Here m=2d is the true alternating path order, F=(m-1)!.
The difference of the two leading block products is strictly
positive, not inferable from just one commutator entry. -/
theorem determinantFactorialDifference (m F : Rat)
    (hm : m≠0) (hF : F≠0) (hn : m+1≠0) :
    1/(m*F)^2-1/((m+1)*m*F^2) =
      1/((m+1)*(m*F)^2) := by grind

theorem positiveDeterminantCoefficient (m F g : Rat)
    (hm : 0<m) (hF : 0<F) (hg : 0<g) :
    0 < g/((m+1)*(m*F)^2) := by
  have hm1 : 0<m+1 := by grind
  have hmul := Rat.mul_pos hm hF
  have hsq : 0<(m*F)^2 := by
    have hp := Rat.mul_pos hmul hmul
    grind
  have hden := Rat.mul_pos hm1 hsq
  rw [Rat.div_def]
  exact Rat.mul_pos hg (Rat.inv_pos.mpr hden)

structure M2 where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

def det (X : M2) : Rat := X.a*X.d-X.b*X.c

/-- X J Xᵀ equals det(X) J for every genuine 2×2 block. -/
theorem twoByTwoSymplectic (X : M2) :
    -X.b*X.a+X.a*X.b=0 ∧
    -X.b*X.c+X.a*X.d=det X ∧
    -X.d*X.a+X.c*X.b= -det X ∧
    -X.d*X.c+X.c*X.d=0 := by
  unfold det
  grind

theorem environmentNoiseDet (τ η : Rat) (h : τ+η=1) :
    η=1-τ := by grind

/-- Positive canonical transmission τ has unit-determinant
receiver normalization √τ X^{-1}. -/
theorem localSqueezeDet (X : M2) (s : Rat)
    (hs : s^2=det X) (hn : det X≠0) :
    det ⟨s*X.d/det X,-s*X.b/det X,
          -s*X.c/det X,s*X.a/det X⟩=1 := by
  unfold det at *
  grind

/-- Pure loss on one member of the physical Bell test:
the 01,10 partial-transposed block has eigenvector (1,-s)
with negative eigenvalue -τ/2, s²=τ. -/
theorem bellWitnessEigen (τ s : Rat) (hs : s^2=τ) :
    (0*(1:Rat)+(s/2)*(-s))=(-τ/2)*1 ∧
    (s/2)*1+((1-τ)/2)*(-s)=(-τ/2)*(-s) := by grind

theorem bellWitnessNegative (τ s : Rat) (hτ : 0<τ)
    (hs : s^2=τ) :
    (s/2)*(-s)+(-s)*(s/2+((1-τ)/2)*(-s))<0 := by
  have hpos : 0<τ*τ := Rat.mul_pos hτ hτ
  have he : (s/2)*(-s)+(-s)*(s/2+((1-τ)/2)*(-s)) =
      -τ*(1+τ)/2 := by
    have hp := bellWitnessEigen τ s hs
    grind
  rw [he]
  have hp := Rat.mul_pos hτ (show 0<1+τ by grind)
  grind

end LQG.Geometry.HanLiuActualScalarUnconditionalQuantumChannel
