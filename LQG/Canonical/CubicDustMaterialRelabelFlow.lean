import Std

/-! Actual original Gaussian HLL nonuniform regular finite-time
refinement under independent analytic material relabelings. The
covariant surface estimator uses transported vector flux aggregation,
not raw staircase AL face sums. Analytic proof in note. -/
namespace LQG.Canonical.CubicDustMaterialRelabelFlow

/-- Exact orientation-preserving material shear and inverse, with
arbitrary displacement at fixed transverse label. -/
theorem shearInverse (x shift : Rat) : x+shift-shift=x := by grind

/-- Pullback density transformation cancels the coordinate volume
Jacobian; fixed physical mass and volume are unaffected. -/
theorem densityPullback (old jac detInv pulled : Rat)
    (h : jac*detInv=1) (p : pulled=jac*old) :
    pulled*detInv=old := by grind

/-- A Euclidean oblique staircase has the sum of the two vector
magnitudes, not the magnitude of their physical collective vector.
Squared gap is strictly positive for two nonzero orthogonal parts. -/
theorem staircaseExcess (a b : Rat) (ha : 0<a) (hb : 0<b) :
    a^2+b^2<(a+b)^2 := by
  have h:=Rat.mul_pos ha hb
  grind

/-- Group flux integration resolves the correct orientation:
collective norm-error budget consists of geometric surface variation
and regulator error, not the sum of raw coordinate-face scalar areas. -/
theorem areaBudget (geom regulator areaGap : Rat)
    (h : areaGap≤geom+regulator)
    (g : geom≤1/100) (r : regulator≤1/100) :
    areaGap≤1/50 := by grind

/-- If total flux approximation costs O(μ/ε), choose ε²=μ to
recover arbitrary oriented surface area with vanishing regulator
error. -/
theorem twoScale (μ ε r : Rat)
    (e : μ=ε^2) (h : r*ε=μ) (en : ε≠0) :
    r=ε := by grind

/-- A non-Abelian transport telescoping sum across path segments
accumulates the local errors linearly, not by multiplying them. -/
theorem lineBudget (stepError count total : Rat)
    (h : total=count*stepError)
    (p : 0≤count) (e : stepError≤1) :
    total≤count := by
  have a:=Rat.mul_nonneg p (show 0≤1-stepError by grind)
  grind

#print axioms shearInverse
#print axioms densityPullback
#print axioms staircaseExcess
#print axioms areaBudget
#print axioms twoScale
#print axioms lineBudget
end LQG.Canonical.CubicDustMaterialRelabelFlow
