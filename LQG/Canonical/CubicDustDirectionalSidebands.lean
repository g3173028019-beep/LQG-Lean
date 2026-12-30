import Std

namespace LQG.Canonical.CubicDustDirectionalSidebands

/-- Real coordinates for the unnormalized omega Fourier readout
a+omega^2*b+omega*c, with omega^2+omega+1=0. -/
def ch (a b c : Rat) : Rat × Rat := (a-b,c-b)
def turn (z : Rat × Rat) : Rat × Rat := (-z.2,z.1-z.2)
def normSq (z : Rat × Rat) : Rat := z.1^2-z.1*z.2+z.2^2

theorem oneNeighbor (a b c : Rat) :
    ch b c a = turn (ch a b c) := by
  apply Prod.ext <;> simp [ch,turn] <;> grind

theorem threeNeighbors (z : Rat × Rat) :
    turn (turn (turn z))=z := by
  rcases z with ⟨a,b⟩
  apply Prod.ext <;> simp [turn] <;> grind

theorem noUniformSideband (a : Rat) : ch a a a=(0,0) := by
  simp [ch] <;> grind

theorem sidebandContrast (a b c : Rat) :
    2*normSq (ch a b c) = (a-b)^2+(b-c)^2+(c-a)^2 := by
  unfold normSq ch
  dsimp
  grind

end LQG.Canonical.CubicDustDirectionalSidebands
