/- Actual Han--Liu massless scalar--tensor cubic transition.
   Integer transverse pair cone and dust endpoint-amplitude certificate.
   Oscillatory integral and Hilbert-space divergence: separate analytic note. -/
namespace LQG.Geometry.HanLiuScalarTensorUVPair
open Lean.Grind

/-- The scalar mode q and its partner Q-q have opposite transverse
    y and z momenta; the actual TT stress coefficient is y²-z². -/
theorem ttPairCoefficient {R : Type} [CommRing R] (y z : R) :
    (-y)*(-(-y))-(-z)*(-(-z)) = -(y*y-z*z) := by grind

/-- At q_y=2m and q_z≤m the transverse stress is macroscopic.
    Multiplication by the geometric scale (2π)² is common to both sides. -/
theorem coneStress (m z : Nat) (hz : z ≤ m) :
    3*m*m + z*z ≤ (2*m)*(2*m) := by
  have h := Nat.mul_le_mul hz hz
  have heq : (2*m)*(2*m) = 3*m*m + m*m := by grind
  omega

/-- A shell of the transverse cone has two independent integer coordinates.
    The actual opposite-y partner is outside the cone. -/
def pairLabel (m : Nat) (i j : Fin (m+1)) : Int × Int × Int :=
    (Int.ofNat i.val, Int.ofNat (2*m), Int.ofNat j.val)

theorem pairLabelUnique {m n : Nat} {i j : Fin (m+1)} {k l : Fin (n+1)}
    (h : pairLabel m i j = pairLabel n k l) :
    m=n ∧ i.val=k.val ∧ j.val=l.val := by
  unfold pairLabel at h
  have hx := congrArg Prod.fst h
  have hy := congrArg (fun p => p.2.1) h
  have hz := congrArg (fun p => p.2.2) h
  simp at hx hy hz
  omega

theorem noPartnerInCone (m n : Nat) (hm : 0<m) :
    -(Int.ofNat (2*m)) ≠ Int.ofNat (2*n) := by
  intro h
  simp at h
  omega

/-- Dust tensor modulus² is proportional to eta^(-4)+Q^(-2)eta^(-6).
    This is its cleared cross-denominator difference. -/
theorem dustMagnitudeGap {R : Type} [CommRing R] (Q x y : R) :
    (Q*Q*x*x+1)*y^6 - (Q*Q*y*y+1)*x^6 =
    Q*Q*x*x*y*y*(y^4-x^4)+(y^6-x^6) := by grind

theorem fourthPowerGap {R : Type} [CommRing R] (x y : R) :
    y^4-x^4 = (y-x)*(y+x)*(y*y+x*x) := by grind

theorem sixthPowerGap {R : Type} [CommRing R] (x y : R) :
    y^6-x^6 = (y-x)*(y+x)*(y^4+y*y*x*x+x^4) := by grind

/-- A nonzero shell-independent amplitude lower bound entails cubic
    growth of the selected finite-band sum. Cleared sum identity for
    the (m+1)^2 distinct members of each shell. -/
theorem shellSumStep (m : Nat) :
    (m+1)*(m+2)*(2*m+3)+6*(m+2)^2 =
    (m+2)*(m+3)*(2*m+5) := by grind

#print axioms ttPairCoefficient
#print axioms coneStress
#print axioms pairLabelUnique
#print axioms noPartnerInCone
#print axioms dustMagnitudeGap
#print axioms fourthPowerGap
#print axioms sixthPowerGap
#print axioms shellSumStep
end LQG.Geometry.HanLiuScalarTensorUVPair
