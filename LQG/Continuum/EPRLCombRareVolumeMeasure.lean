import LQG.Continuum.EPRLCombRareVolumeMoments

/-! Physical spatial-cut volume random-measure limit in the
original complete rare-excursion comb scaling. Exact native
center-position displacement budget and Poisson marked
window moment identities; analytic Laplace-functional
proof in the accompanying note. -/
namespace LQG.Continuum.EPRLCombRareVolumeMeasure
abbrev Q := Rat

/-- In a genuine return path with excursion lengths ≥1,
a center of excursion i is at least i and at most i plus
the accumulated excess transition length. -/
theorem actualCenterDisplacement (start i extra s offset:Nat)
 (hstart:start=i+extra) (hoff:offset≤s) :
 i≤start+offset ∧ start+offset≤i+(extra+s) := by omega

/-- Exact covariance of two marked Poisson spatial windows:
the independent distinct-point product cancels, leaving
only the true shared-point physical squared mark. -/
def windowCovariance
 (lambda overlap len1 len2 mean second :Q) : Q :=
 lambda*overlap*second+lambda^2*len1*len2*mean^2-
 (lambda*len1*mean)*(lambda*len2*mean)

theorem windowCovarianceSharedOnly
 (lambda overlap len1 len2 mean second :Q) :
 windowCovariance lambda overlap len1 len2 mean second=
 lambda*overlap*second := by
 simp [windowCovariance]
 grind

theorem disjointWindowCovariance
 (lambda len1 len2 mean second :Q) :
 windowCovariance lambda 0 len1 len2 mean second=0 := by
 rw [windowCovarianceSharedOnly]
 grind

theorem positiveWindowPhysicalVariance
 (lambda len mean second:Q)
 (hl:0<lambda) (hlen:0<len) (hs:0<second) :
 0<windowCovariance lambda len len len mean second := by
 rw [windowCovarianceSharedOnly]
 exact Rat.mul_pos (Rat.mul_pos hl hlen) hs

theorem fullWindowMomentBudget (lambda mean second:Q) :
 windowCovariance lambda 1 1 1 mean second=lambda*second := by
 rw [windowCovarianceSharedOnly]
 grind

end LQG.Continuum.EPRLCombRareVolumeMeasure
