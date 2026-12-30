import Std
namespace LQG.Canonical.CubicDustGaussianInterface

/-- An exact weak summation-by-parts representation of the continuum ADM
bracket on a periodic one-dimensional base. This is NOT the HLL stencil. -/
def weakEdge (j fL fR nL nR : Rat) := j*(fL*nR-nL*fR)
def sourceAt (jm jp nm np : Rat) := jp*np-jm*nm

theorem antisym (j fL fR nL nR : Rat) :
    weakEdge j fL fR nL nR = -weakEdge j nL nR fL fR := by
  unfold weakEdge; grind

/-- Coefficients of the central smooth test before taking the distributional
limit: there are *two* normal-current contributions at an interface. -/
theorem jumpDecomposition (jm jp nm nc np : Rat) :
    sourceAt jm jp nm np =
      nc*(jp-jm)+jp*(np-nc)+jm*(nc-nm) := by
  unfold sourceAt; grind

theorem gather (jm jp fm fc fp nm nc np : Rat) :
    weakEdge jm fm fc nm nc+weakEdge jp fc fp nc np =
      fc*sourceAt jm jp nm np+nc*(jm*fm-jp*fp) := by
  unfold weakEdge sourceAt; grind

/-- A single sign reversal -1 -> +1 for constant current yields the full
weight 4j when a unit test is applied to its two adjacent sites. -/
theorem singleInterface (j : Rat) :
    sourceAt j j (-1) 1+sourceAt j j (-1) 1=4*j := by
  dsimp [sourceAt]; grind
theorem noSpuriousCurrent (n0 n1 n2 : Rat) :
    sourceAt 0 0 n0 n2=n1*(0-0) := by dsimp [sourceAt]; grind

/-- At the first limiting contact the profile is a quadratic, not a
spatially transversal simple zero. Its two later interfaces must be
treated separately, rather than evaluating sign' at a multiple root. -/
theorem firstContact (sx cx : Rat) :
    (1+(3/5)*sx)-(4/5)*cx = 1-((4/5)*cx-(3/5)*sx) := by grind

#print axioms jumpDecomposition
#print axioms gather
end LQG.Canonical.CubicDustGaussianInterface
