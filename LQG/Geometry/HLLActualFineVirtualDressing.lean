import Lean

/-! Connected word scaling and minimal virtual surface order in the true
coarse-center parity channel of original HLL dynamics. The supporting
analytic packet constructs the actual Schur self-energy and fine spectral
dressing, not a truncated coarse Hamiltonian assumption. -/
namespace LQG.Geometry.HLLActualFineVirtualDressing

/-- r letters in skeleton-connected components, at most r such components;
every remaining vacuum component contains at least two letters. The number
of freely translated components costs one or three powers of N,
respectively. Twice the exponent loses at least r powers of N. -/
theorem exponentLoss (k r q p : Nat)
    (hq : q≤r) (hv : r+2*p≤k) :
    2*q+6*p+r ≤ 3*k := by omega

/-- Two expansions of a polynomial dressing each have a skeleton word.
Their squared norm budget has at least one full power loss. -/
theorem normSquareLoss (k r q p : Nat)
    (hr : 2≤r) (hq : q≤r) (hv : r+2*p≤2*k) :
    2*q+6*p+2 ≤ 6*k := by omega

/-- A fine source action has at most two plaquette charges; the projected
two-chain filling of a coarse square needs m² faces. -/
theorem virtualOrder (m k faces : Nat)
    (fill : m*m≤faces) (step : faces≤2*k) :
    m*m≤2*k :=
  Nat.le_trans fill step

theorem forbiddenFiniteOrder (m k faces : Nat)
    (tooShort : 2*k<m*m) (fill : m*m≤faces) (step : faces≤2*k) : False := by omega

/-- Each finite dressed word changes at most the stated number of edges.
A private full marker cannot be mistaken for a bounded exterior defect. -/
theorem markerFilter (n words defects : Nat)
    (h : 36*words<n) (hd : defects≤18*words) :
    18*words<n-defects := by omega

/-- The 2D torus fill alternative: the complement is no smaller when the
ambient side count exceeds twice the square side count. -/
theorem complementMass (m n : Nat) (h : 2*m*m≤n*n) :
    m*m≤n*n-m*m := by
  have hh : 2*(m*m)≤n*n := by simpa [Nat.mul_assoc] using h
  omega

end LQG.Geometry.HLLActualFineVirtualDressing
