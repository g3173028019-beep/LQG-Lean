import LQG.Canonical.CubicDustStrictNoncollapsedDomain

/-! Exact cutoff and spectrum arithmetic for the original signed-output
near-zero correction. The actual nonzero singular-value gap is NOT
assumed. Analytic note canonical-dust-strict-near-zero-singular-correction.md. -/
namespace LQG.Canonical.CubicDustStrictNearZeroCorrection

/-- Square-norm spectral split of the exact finite correction:
small positive singular directions are not a row kernel. -/
theorem correctionSplit (δ small large residual σ2 : Rat)
    (hσ : 0<σ2) (h : δ≤small+large)
    (hlarge : σ2*large≤residual) :
    σ2*δ≤σ2*small+residual := by
  have hm:=Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hσ)
  grind

/-- If the actual necessary correction is not negligible and the
large-singular contribution is small, a genuinely positive small
singular band carries the remainder. -/
theorem smallBandNecessary (δ small large lower : Rat)
    (h : δ≤small+large) (hlo : lower≤δ)
    (hlarge : 2*large≤lower) :
    lower≤2*small := by grind

/-- The corrected finite regular state is compared in the actual
unbounded physical root action with its regular-shell norm bound;
ambient smallness alone is insufficient. -/
theorem trueRootCorrection (out old δ shell : Rat)
    (h : out≤old+shell*δ) : out-old≤shell*δ := by grind

/-- For squared physical correction threshold J^-1, strict
low-energy correction only needs smallness of the positive
singular spectral overlap at this stronger weighted scale. -/
theorem weightedSplit (J δ small large bound : Rat)
    (hJ : 0≤J) (h : δ≤small+large)
    (h1 : J*small≤bound) (h2 : J*large≤bound) :
    J*δ≤2*bound := by
  have hm:=Rat.mul_le_mul_of_nonneg_left h hJ
  grind

/-- Strict energy, unchanged actual positive output volume:
using inverse weight after the signed word, not before. -/
theorem inverseOutputBudget (q W V c : Rat)
    (hc : 0<c) (hV : c≤V) (hq : 0≤q)
    (h : q*V≤W) : c*q≤W := by
  have hm:=Rat.mul_le_mul_of_nonneg_left hV hq
  grind

/-- Product of all nonzero eigenvalues of the integral
representation has absolute value ≥1. With individual eigenvalue
x and remaining product bounded, this clears the inverse bound. -/
theorem integralSpectrumBound (x rest cap : Rat)
    (hx : 0≤x) (hi : 1≤x*rest) (hr : rest≤cap) :
    1≤x*cap := by
  have h:=Rat.mul_le_mul_of_nonneg_left hr hx
  grind

/-- Covariant total-spin ≤1 costs at most 3 via the penultimate
recoupling label, and a further 3 magnetic multiplicity. -/
theorem dimensionEnvelope (d labels1 labels2 labels3 penultimate mag n : Nat)
    (hd : d≤labels1*labels2*labels3*penultimate*mag)
    (h1 : labels1≤12*n+1) (h2 : labels2≤12*n+1)
    (h3 : labels3≤12*n+1) (hp : penultimate≤3) (hm : mag≤3) :
    d≤9*(12*n+1)^3 := by
  have ha:=Nat.mul_le_mul h1 h2
  have hb:=Nat.mul_le_mul ha h3
  have hc:=Nat.mul_le_mul hb hp
  have hf:=Nat.mul_le_mul hc hm
  grind

#print axioms correctionSplit
#print axioms smallBandNecessary
#print axioms trueRootCorrection
#print axioms weightedSplit
#print axioms inverseOutputBudget
#print axioms integralSpectrumBound
#print axioms dimensionEnvelope

end LQG.Canonical.CubicDustStrictNearZeroCorrection
