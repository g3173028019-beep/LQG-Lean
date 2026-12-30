import Std

namespace LQG.Canonical.CubicDustLTBShearMeasure

/-- q=(R/M)dM/dR. If b=Rdot/R, the physical radial expansion is
b(q−1)/2, total expansion b(q+3)/2, and shear squared is
b²(q−3)²/12 under the usual half-contraction convention. On a flat
parabolic LTB slice the quadratic Hamiltonian combination is 2q b². -/
theorem scalarCancellation (q b : Rat) :
    (2/3 : Rat)*(b*(q+3)/2)^2 - 2*(b*b*(q-3)^2/12) = 2*q*b*b := by grind

/-- The mean dominates the local dust density: 0≤q≤3. The signed
linear errors in the two logarithmic radial weights integrate exactly
to the shell mass increment ∫Mq dlog R, not an unbounded log term. -/
theorem logRemainders (q : Rat) (hq : 0≤q) (h3 : q≤3) :
    0 ≤ (q+3)^2-9 ∧ (q+3)^2-9 ≤ 9*q ∧
    0 ≤ 9-(q-3)^2 ∧ 9-(q-3)^2 ≤ 6*q := by
  have a := Rat.mul_nonneg hq (show 0≤3-q by grind)
  have b := Rat.mul_nonneg hq hq
  grind

/-- Jk = ∫ M q^k dlog R. At k=1 this is exactly the enclosed mass:
the indicated linear combination eliminates the singular J0 and J2
terms together. The common 2π/3 factor is divided out here. -/
theorem integratedConstraint (J₀ J₁ J₂ : Rat) :
    (2/3 : Rat)*(3*(J₂+6*J₁+9*J₀)) -
      2*(J₂-6*J₁+9*J₀) = 24*J₁ := by grind

/-- S here is ∫σ² and V is proper volume; E is the cell's mean
expansion. The radial boundary terms give exactly Var(θ)V=3S. -/
theorem cellVariance (E V S thetaSq massPi : Rat)
    (boundaryCharge : (2/3 : Rat)*thetaSq-2*S=16*massPi)
    (boundaryExpansion : V*E*E=24*massPi) :
    thetaSq-V*E*E = 3*S := by grind

/-- Even if a defect is concentrated in different places inside each
fine cell, comparison against test functions sees only their oscillation
there and the matched masses. No independence or ensemble average. -/
theorem mergeSmallCells (n : Nat) (errors caps : Fin n → Rat)
    (control : ∀ i, -caps i ≤ errors i ∧ errors i ≤ caps i) :
    ∀ xs : List (Fin n),
      -(xs.map caps).sum ≤ (xs.map errors).sum ∧
      (xs.map errors).sum ≤ (xs.map caps).sum := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := control x
    simp only [List.map_cons, List.sum_cons]
    grind

end LQG.Canonical.CubicDustLTBShearMeasure
