import Std

namespace LQG.Canonical.CubicDustHiddenFLRW

structure K where
  xx : Rat
  yy : Rat
  zz : Rat
  xy : Rat
  xz : Rat
  yz : Rat

def energy (k : K) : Rat :=
  k.xx*k.yy+k.xx*k.zz+k.yy*k.zz-k.xy*k.xy-k.xz*k.xz-k.yz*k.yz

def trK (k : K) : Rat := k.xx+k.yy+k.zz

def isotropicShift (k : K) (g : Rat) : K :=
  {k with xx:=k.xx+g, yy:=k.yy+g, zz:=k.zz+g}

/-- The exact Hamiltonian constraint, not a perturbative density estimate,
on a flat spatial metric even for a non-diagonal second form. -/
theorem shiftEnergy (k : K) (g : Rat) :
    energy (isotropicShift k g) = energy k+2*g*trK k+3*g*g := by
  dsimp [energy, isotropicShift, trK]
  grind

/-- Bound after changing the momentum constraint by −2∇g. A uniform
timelike margin survives regardless of the central plateau height. -/
theorem shellMargin (e j tr k g dg : Rat) (hg : 0 ≤ g)
    (h₀ : 3*k*k ≤ e-2*j) (h₁ : 3*k ≤ tr)
    (h₂ : 4*dg ≤ 2*(k+g)*(k+g)) :
    (k+g)*(k+g) ≤ (e+2*g*tr+3*g*g)-2*(j+2*dg) := by
  have h := Rat.mul_nonneg hg (show 0 ≤ tr-3*k by grind)
  grind

/-- Exact signs of both future expansions on the same initial round sphere,
after multiplication by its positive area radius. -/
theorem trapped (R M : Rat) (hit : 1 < R*M) :
    2-2*R*M < 0 ∧ -2-2*R*M < 0 := by grind

theorem baseUntrapped (B R e : Rat) (small : R*B < 1)
    (bound : -2*R*B ≤ e) : 0 < 2+e := by grind

/-- Flat dust collapse with a=z², T−t=2z³/(3M). The conformal null
distance from initial z=1 to z=0 is 2/M, not the proper-time 2/(3M). -/
theorem conformalRadius (zM r : Rat) (hz : zM*r=2) :
    3*(zM*(r/3))=2 := by grind

end LQG.Canonical.CubicDustHiddenFLRW
