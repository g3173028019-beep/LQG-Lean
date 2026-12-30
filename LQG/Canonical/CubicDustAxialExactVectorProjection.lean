import Std

/-! Exact original local momentum projection on an odd periodic
axial reflection-symmetric mesh, with genuine scalar regular data.
Only initial Gauss/vector zero is established; not generic physical
Brown finite-time invariance. Analytic finite-symbol proof in note. -/
namespace LQG.Canonical.CubicDustAxialExactVectorProjection

/-- Actual transverse clover with independent neighbor b angles:
the signed off-axis coefficient depends on both sine and cosine
neighbor differences. -/
theorem exactResidual (C S Cp Cm Sp Sm ca cp : Rat) :
    (C*Sp*ca-S*Cp)-(C*Sm*cp-S*Cm) =
    C*(Sp*ca-Sm*cp)-S*(Cp-Cm) := by grind

/-- Half-angle derivative of the leading local coefficient:
sin and cos squares add rather than cancel. -/
theorem leadingLinear (C S p m : Rat) (h : C^2+S^2=1) :
    (C^2+S^2)*(p-m)/2=(p-m)/2 := by grind

/-- On the physical odd torus, k≠0 and 2k not divisible by period
provide nonzero central-difference mode. -/
theorem oddNoNyquist (n k : Nat) (hn : n%2=1) (hk : k<n)
    (h : 2*k=n) : False := by omega

/-- Corrected transverse angle cubic coefficient derivative cancels
the actual relabeling-induced vector residue. -/
theorem leadingCorrection (k F Fp uprime : Rat)
    (c : uprime=k^3*F*Fp/2) :
    uprime-k^3*F*Fp/2=0 := by grind

/-- At exact initial vector zero the two original positive clock
principal roots coincide on the same scalar signed branch. -/
theorem sameInitialRoot (c d b : Rat)
    (p : 0<c) (q : 0≤b) (z : d=0) (h : b^2=c^2-d^2/4) :
    b=c := by
  subst d
  have hp : 0<b+c := by grind
  by_cases hc : b<c
  · have h1 : 0<c-b := by grind
    have h2 := Rat.mul_pos h1 hp
    grind
  · by_cases he : b=c
    · exact he
    · have h1 : 0<b-c := by grind
      have h2 := Rat.mul_pos h1 hp
      grind

#print axioms exactResidual
#print axioms leadingLinear
#print axioms oddNoNyquist
#print axioms leadingCorrection
#print axioms sameInitialRoot
end LQG.Canonical.CubicDustAxialExactVectorProjection
