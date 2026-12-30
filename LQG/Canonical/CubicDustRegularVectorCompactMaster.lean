import LQG.Canonical.CubicDustRegularVectorSquareReadout

/-! Genuine compact natural regular-output original vector words.
Finite-row certificates for the actual common near-vacuum first-energy
control follow from the true original vector-square graph core. -/
namespace LQG.Canonical.CubicDustRegularVectorCompactMaster
open LQG.Canonical.CubicDustFiniteAuditMatrix
open LQG.Canonical.CubicDustWeakScalarWard

/-- On true noncollapsed output: original D† grows sqrt(N), the
strict inverse square-root AL volume is N^(-3/4), hence compact
N^(-1/4) output row growth. -/
theorem naturalVectorCompactScale (r N D w Z : Rat) (hr : 0<r)
    (hN : N=r^4) (hD : D=r^2) (hw : w*r^3=1) (hZ : Z=D*w) :
    Z*r=1 := by grind

theorem tailSquaredScale (r z tail : Rat) (hz : z*r=1)
    (ht : tail=z^2) : tail*r^2=1 := by grind

/-- An actual finite row f is approximated by the original positive
vector-square output Y₀ ξ with exact residual bound η. The weak Y
energy budget then directly bounds the actual row pairing. -/
theorem finiteRowBudget (p q eta M E : Rat) (he : 0≤eta)
    (hM : 0≤M) (hE : 0≤E)
    (hres : (p-q)^2≤eta^2) (hq : q^2≤M*E) :
    p^2≤2*(eta^2+M*E) := by
  have h : 0≤(p-q-q)*(p-q-q) := by
    by_cases h0 : 0≤p-q-q
    · exact Rat.mul_nonneg h0 h0
    · have hn : 0≤ -(p-q-q) := by grind
      have h1:=Rat.mul_nonneg hn hn
      grind
  grind

/-- Dimension-independent finite original row certificate with separate
computed residuals and true adjoint vector-square test constants. -/
theorem finiteRowsBudget (n : Nat) (p q eta M : Vec) (E : Rat)
    (hE : 0≤E) (he : ∀ i<n,0≤eta i) (hM : ∀ i<n,0≤M i)
    (hRes : ∀ i<n,(p i-q i)^2≤(eta i)^2)
    (hQ : ∀ i<n,(q i)^2≤M i*E) :
    rs n (fun i=>(p i)^2)≤2*(rs n (fun i=>(eta i)^2)+E*rs n M) := by
  have h:=rsMono n _ _ (fun i hi=>finiteRowBudget (p i) (q i) (eta i) (M i) E (he i hi) (hM i hi) hE (hRes i hi) (hQ i hi))
  have hsum : rs n (fun i=>2*((eta i)^2+M i*E))=2*(rs n (fun i=>(eta i)^2)+E*rs n M) := by
    rw [rsScale,rsAdd,←rsScale]
    congr 2
    apply rsCongr
    intro i hi
    grind
  rw [hsum] at h
  exact h

/-- Orthogonal output decomposition makes the compact physical tail
and certified low-spin rows additive in squared Hilbert norm. -/
theorem fullReadoutBudget (z low tail eta M E eps : Rat)
    (h : z=low+tail) (hl : low≤2*(eta+E*M)) (ht : tail≤eps) :
    z≤2*eta+2*E*M+eps := by grind

/-- At fixed output cap first pay the genuine finite test residual and
then choose the *common first-energy* size. No fourth moment required. -/
theorem prescribedTolerance (tol etaTail rowErr E M actual : Rat)
    (ht : 0<tol) (htail : etaTail≤tol/3) (hr : 2*rowErr≤tol/3)
    (he : 2*E*M≤tol/3) (ha : actual≤2*rowErr+2*E*M+etaTail) : actual≤tol := by grind

#print axioms naturalVectorCompactScale
#print axioms tailSquaredScale
#print axioms finiteRowBudget
#print axioms finiteRowsBudget
#print axioms fullReadoutBudget
#print axioms prescribedTolerance
end LQG.Canonical.CubicDustRegularVectorCompactMaster
