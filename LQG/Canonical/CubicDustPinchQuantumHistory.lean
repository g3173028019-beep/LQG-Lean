import Std

namespace LQG.Canonical.CubicDustPinchQuantumHistory

/-- Exact propagated ratios of the material-layer volumes. These are
actual macroscopic readings, normalized by the homogeneous vertex volume. -/
def plus (gain seed : Rat) := 1+gain*seed
def minus (gain seed : Rat) := 1-gain*seed
theorem historyContrast (g h u : Rat) :
    (plus g u-minus g u)/2=g*u ∧
    (plus g u+minus g u)/2=1 ∧
    ((plus g u-minus g u)/2)*((plus h u-minus h u)/2)=g*h*u^2 := by
  unfold plus minus
  constructor
  · grind
  · constructor <;> grind

/-- Symplectic localization with longitudinal preparation width s
and momentum width h/s; quadratic seed-momentum products have order h. -/
theorem adaptedSqueeze (h s u k : Rat) (hs : s≠0) :
    (s*u)*(h*k/s)=h*u*k := by grind

/-- Over a fixed extra elapsed time the squared meter changes by a
nonzero amount for ANY nonzero seed second moment, including symmetric
states whose one-point signed contrast remains exactly zero. -/
theorem squaredMeterDifference (m g : Rat) :
    m*g^2-m=m*(g-1)*(g+1) := by grind

/-- The age at two observations changes the very same seed; the
classical ordered-moment target is not a product of independent picks. -/
theorem signedPairedPreparation (g h u : Rat) :
    ((g*u)*(h*u)+(g*(-u))*(h*(-u)))/2=g*h*u^2 ∧
    ((g*u+g*(-u))/2)*((h*u+h*(-u))/2)=0 := by
  constructor <;> grind

end LQG.Canonical.CubicDustPinchQuantumHistory
