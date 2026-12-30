import Std
namespace LQG.Canonical.CubicDustMaterialPancake

/-- In comoving Gaussian normal coordinates x is the collapsing direction.
T is measured to the contraction origin; T>b before the first singularity. -/
def volume (T b : Rat) := T*(T-b)
def energy (T b κ : Rat) := 4/(3*κ*volume T b)
theorem restDensity (T b κ : Rat) (hh : volume T b ≠ 0) (hk : κ≠0) :
    volume T b * energy T b κ = 4/(3*κ) := by
  unfold energy
  grind

/-- The squared Ricci density is a reciprocal-volume observable even
though the Hamiltonian density and x-normal area do not blow up. -/
theorem weightedSquare (T b : Rat) (h : volume T b ≠ 0) :
    volume T b * (4/(3*volume T b))^2 = 16/(9*volume T b) := by grind

/-- Real Poisson-kernel form for a grid translated by phase alpha.
z=exp(-n eta), c=cos(2 pi alpha). -/
def gridContrast (z c : Rat) := (1-z*z)/(1-2*z*c+z*z)

theorem aligned (z : Rat) (hm : z≠1) :
    gridContrast z 1=(1+z)/(1-z) := by
  dsimp [gridContrast]; grind
theorem halfShift (z : Rat) (hp : z≠ -1) :
    gridContrast z (-1)=(1-z)/(1+z) := by
  dsimp [gridContrast]; grind

theorem reciprocalPhases (z : Rat) (h0 : z≠1) (h1 : z≠ -1) :
    gridContrast z 1*gridContrast z (-1)=1 := by
  rw [aligned z h0,halfShift z h1]; grind

#print axioms restDensity
#print axioms reciprocalPhases
end LQG.Canonical.CubicDustMaterialPancake
