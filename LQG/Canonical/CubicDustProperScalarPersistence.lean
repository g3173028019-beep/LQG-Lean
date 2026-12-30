import LQG.Canonical.CubicDustAggregateFiniteInterval

/-! All-time true Gaussian scalar magnitude comparison with original
natural output-volume weights. The original operator closures and
fractional spectral order are proven analytically in the accompanying
note. Here the finite rectangular weight and exact probability budgets
are checked without simultaneous spectral diagonalization. -/
namespace LQG.Canonical.CubicDustProperScalarPersistence
open LQG.Canonical.CubicDustFiniteAuditMatrix
open LQG.Canonical.CubicDustMatrixQuadrature

/-- A genuine diagonal output weight bounded by B² gives the actual
rectangular weighted word Gram bound, including all shifted outputs. -/
theorem weightedWordDomination (m n : Nat) (C : Mat) (d : Vec) (B : Rat)
    (hd : ∀ i<m, d i≤B^2) : Loewner n (weightedGram m C d) (scaleMat (B^2) (gram m C)) := by
  intro x
  rw [weightedGramQuadratic,scaleQuad,gramQuadratic]
  unfold dot weighted
  rw [←rsScale]
  apply rsMono
  intro i hi
  have h0:=normSqPos 1 (fun _=>mv n C x i)
  have h1 : 0≤mv n C x i*mv n C x i := by
    simp [dot,rs] at h0
    grind
  have h2:=Rat.mul_le_mul_of_nonneg_right (hd i hi) h1
  grind

/-- Since the norm of the output weight is bounded, positive fractional
order transfers the genuine closed scalar magnitude budget to the weighted
one. This verifies the resulting finite comparison of scalar budgets. -/
theorem meanBudget (n : Nat) (m e : Vec) (B E : Rat) (hB : 0≤B)
    (h : ∀ i<n,m i≤B*e i) (he : rs n e≤E) : rs n m≤B*E := by
  have hi:=rsMono n m (fun i=>B*e i) h
  rw [rsScale] at hi
  exact Rat.le_trans hi (Rat.mul_le_mul_of_nonneg_left he hB)

/-- Actual individual high-spectrum probabilities sum to at most BE/d.
These are separate Born probabilities, not a presumed joint spectrum. -/
theorem weightedSpectralBudget (n : Nat) (p e : Vec) (B E d : Rat)
    (hB : 0≤B) (hd : 0<d) (h : ∀ i<n,d*p i≤B*e i) (he : rs n e≤E) :
    d*rs n p≤B*E := by
  rw [←rsScale]
  exact meanBudget n _ _ B E hB h he

/-- The natural inverse square-root volume coefficient and strict
positive-volume bounded output coefficient have the same elementary order. -/
theorem reciprocalWeight (v a w : Rat) (ha : 0<a) (hv : a≤v)
    (hw : 0≤w) (h : v*w^2=1) : a*w^2≤1 := by
  have hn : 0≤w^2 := by have z:=Rat.mul_nonneg hw hw; grind
  have h1:=Rat.mul_le_mul_of_nonneg_right hv hn
  grind

/-- Apply one genuine strictly positive output-volume projection and
compare regularized and unregularized inverse-square-root weights. If
s=√v and r=√(v+ε), then (1/s−1/r)sr(s+r)=ε exactly. -/
theorem inverseRootDifference (v eps s r w0 w1 : Rat)
    (hs : s^2=v) (hr : r^2=v+eps) (h0 : s*w0=1) (h1 : r*w1=1) :
    (w0-w1)*s*r*(s+r)=eps := by grind

/-- Strict positive-volume cutoff v≥a gives the uniform derivative bound
ε/(2a^(3/2)), after clearing the strictly positive denominator. -/
theorem inverseRootDifferenceBound (v eps s r a w0 w1 : Rat)
    (ha : 0<a) (he : 0≤eps) (hs : a≤s) (hr : s≤r)
    (hs2 : s^2=v) (hr2 : r^2=v+eps) (hw0 : s*w0=1) (hw1 : r*w1=1) :
    0≤w0-w1 ∧ 2*a^3*(w0-w1)≤eps := by
  have hspos : 0<s := by grind
  have hrpos : 0<r := by grind
  have hsum : 0<s+r := by grind
  have hmul:=Rat.mul_pos (Rat.mul_pos hspos hrpos) hsum
  have hdiff:=inverseRootDifference v eps s r w0 w1 hs2 hr2 hw0 hw1
  have hdp : 0≤w0-w1 := by
    have z : 0*(s*r*(s+r))≤(w0-w1)*(s*r*(s+r)) := by grind
    exact Rat.le_of_mul_le_mul_right z hmul
  have h1:=Rat.mul_le_mul_of_nonneg_right hs (Rat.le_of_lt ha)
  have h2:=Rat.mul_le_mul_of_nonneg_left (show a≤r by grind) (Rat.le_of_lt hspos)
  have h3 : a*a≤s*r := by grind
  have h4:=Rat.mul_le_mul_of_nonneg_left (show 2*a≤s+r by grind) (Rat.mul_nonneg (Rat.le_of_lt ha) (Rat.le_of_lt ha))
  have h5:=Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt hsum)
  have h6 : 2*a^3≤s*r*(s+r) := by grind
  have h7:=Rat.mul_le_mul_of_nonneg_right h6 hdp
  exact ⟨hdp,by grind⟩

/-- Sequential genuine projectors: the actual norm loss L bounds
1−realOverlap from below by L/2. No commutation is needed. -/
theorem overlapLoss (L u : Rat) (hL : 0≤L) (hu : 0≤u) (hs : u^2≤1-L) :
    L≤2*(1-u) := by
  have h0 : 0≤(1-u)*(1-u) := by
    by_cases h : 0≤1-u
    · exact Rat.mul_nonneg h h
    · have h1 : 0≤u-1 := by grind
      have h2:=Rat.mul_nonneg h1 h1
      grind
  grind

/-- Cauchy applied to the true discarded sequential components gives
L²≤4 p L, hence L≤4p, for sum p of unmeasured individual failures. -/
theorem sequentialFailureBound (L p z : Rat) (hL : 0≤L) (hp : 0≤p)
    (h : L≤2*z) (hz : 0≤z) (hC : z^2≤p*L) : L≤4*p := by
  by_cases h0 : 0<L
  · have h1:=Rat.mul_le_mul_of_nonneg_left h hL
    have h2:=Rat.mul_le_mul_of_nonneg_right h (show 0≤2*z by grind)
    have h3 : L*L≤4*p*L := by grind
    exact Rat.le_of_mul_le_mul_right h3 h0
  · grind

/-- Real sequential-projector norm budget with explicit pair overlap. -/
theorem sequentialLoss (L p overlap : Rat) (hL : 0≤L) (hp : 0≤p)
    (ho : 0≤overlap) (hO : overlap^2≤1-L) (hc : (1-overlap)^2≤p*L) :
    L≤4*p := by
  have h1:=overlapLoss L overlap hL ho hO
  have h2:0≤1-overlap := by grind
  exact sequentialFailureBound L p (1-overlap) hL hp h1 h2 hc

/-- Example exact common low-spectrum sequence E∼q⁴ (q=t^1/96),
regularizer ε=q², threshold d=q, giving all-time failure budget q² exactly. -/
theorem physicalScaling (q E eps invRoot d p : Rat) (hq : 0<q)
    (he : E=q^4) (hr : eps=q^2) (hi : invRoot*q=1) (hd : d=q)
    (h : d*p≤invRoot*E) : p≤q^2 := by
  have hI : 0<invRoot := by
    by_cases h0 : 0<invRoot
    · exact h0
    · have h1:0≤ -invRoot := by grind
      have h2:=Rat.mul_nonneg h1 (Rat.le_of_lt hq)
      grind
  have h1:=Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hq)
  have h2 : (q*q)*p≤(q*q)*q^2 := by grind
  exact Rat.le_of_mul_le_mul_left h2 (Rat.mul_pos hq hq)

#print axioms weightedWordDomination
#print axioms meanBudget
#print axioms weightedSpectralBudget
#print axioms reciprocalWeight
#print axioms inverseRootDifferenceBound
#print axioms sequentialFailureBound
#print axioms sequentialLoss
#print axioms physicalScaling
end LQG.Canonical.CubicDustProperScalarPersistence
