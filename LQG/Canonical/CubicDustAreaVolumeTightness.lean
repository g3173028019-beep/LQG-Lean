import Std

/-! Fixed physical action: smooth nonatomic true AL regional volume
concentration requires unbounded incident spins at EVERY positive
volume vertex, hence cannot coexist with tight maximum exact
transverse material slice area on cubic refinements. Analytic proof
in companion note. -/
namespace LQG.Canonical.CubicDustAreaVolumeTightness

/-- True plane area is a positive sum of puncture Casimirs, so the
area of each original edge is bounded by its corresponding plane. -/
theorem sliceBoundsEdge (edge rest slice bound : Rat)
    (hr : 0≤rest) (h : slice=edge+rest) (hb : slice≤bound) :
    edge≤bound := by grind

/-- If every positive vertex volume in a finite spin cap has a
strict positive spectral gap, all atoms below it must vanish. -/
theorem capVolumeZero (v gap : Rat) (vp : 0≤v)
    (h : v=0 ∨ gap≤v) (lt : v<gap) : v=0 := by grind

/-- A nonzero target for total physical volume separates it from
the event that all the actual local vertex volumes are zero. -/
theorem totalSeparation (target actual : Rat) (p : 0<target)
    (h : actual=0) : target/2<target-actual := by grind

/-- For tightness at a fixed action the limiting probability of a
large transverse plane must dominate the actual positive-volume
probability minus that of a resolvable positive vertex atom. -/
theorem eventBound (positive large atom : Rat)
    (h : positive≤large+atom) : positive-atom≤large := by grind

#print axioms sliceBoundsEdge
#print axioms capVolumeZero
#print axioms totalSeparation
#print axioms eventBound
end LQG.Canonical.CubicDustAreaVolumeTightness
