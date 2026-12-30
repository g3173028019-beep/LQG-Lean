import Std

namespace LQG.Canonical.ImprovedDustConfinedSpectrum

def geom (r : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => geom r n * r

theorem geomAdd (r : Rat) (m n : Nat) :
    geom r (m+n) = geom r m * geom r n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    simp only [Nat.add_succ, geom, ih]
    grind

/-- Off-source massive Dirichlet-free Green recurrence, after
multiplying by r=exp(-gamma). n+1 is any positive distance. -/
theorem greenAway (r : Rat) (n : Nat) :
    (1+r^2)*geom r (n+1) - r*geom r n - r*geom r (n+2)=0 := by
  simp only [geom]
  grind

/-- At the source the residual is r times 2 sinh(gamma). -/
theorem greenSource (r : Rat) :
    1+r^2-r*r-r*r = 1-r^2 := by grind

/-- The pinned-center image on the same arm; j is the shorter
distance and k the displacement. -/
theorem imageTerm (r : Rat) (j k : Nat) :
    geom r k - geom r (k+(j+j)) =
    geom r k * (1-geom r j * geom r j) := by
  rw [geomAdd r k (j+j), geomAdd r j j] <;> grind

/-- If two sites are separated by the central anchor, the full
Green column is exactly the outer product removed at that anchor. -/
theorem oppositeArms (r : Rat) (i j : Nat) :
    geom r (i+j) - geom r i * geom r j=0 := by
  rw [geomAdd] <;> grind

/-- Radial oscillator eigenvalue for every Laguerre mode solving
the degree-n equation. y=2 sqrt(B/A) x. -/
theorem continuumFrequency (y n F dF ddF : Rat)
    (h : y*ddF + (2-y)*dF + n*F = 0) :
    2*F + (2*y-4)*dF - 2*y*ddF = 2*(n+1)*F := by grind

/-- Normalization of the lattice-to-continuum level spacing:
2 cosh(gamma)=2+rho², so 4 sinh²(gamma)=4rho²+rho⁴. -/
theorem spacing (rho : Rat) :
    (2+rho^2)^2-4=4*rho^2+rho^4 := by grind

end LQG.Canonical.ImprovedDustConfinedSpectrum
