import Std

namespace LQG.Canonical.CubicDustLocalMaterialPinch

/-- Coefficient of r/a in the rho-affine two-layer limiting positive energy.
The common transverse extrinsic parameter is k, its antisymmetric part d. -/
def raw (g k d : Rat) : Rat :=
  (1+g)*(2*k+d)*(2*k+d)/8-g*(k+d)*(k+d)/2

theorem twoLayerScalar (g k d : Rat) :
    raw g k d = k*k/2+(1-g)*k*d/2+(1-3*g)*d*d/8 := by
  dsimp [raw]
  grind

/-- No assumption on the individual layer magnitudes. The antisymmetric
normal derivative remains present even when k0=k1 holds on the orbit. -/
theorem signedCoefficient (g k d r0 r1 : Rat) :
    r0*raw g k d+r1*raw g k (-d) =
    (r0+r1)*(k*k/2+(1-3*g)*d*d/8)
    +(r0-r1)*(1-g)*k*d/2 := by
  dsimp [raw]
  grind

/-- beta=1 is not a homogeneous reduction: to leading order the material
contrast is exactly frozen while the common positive volume shrinks. -/
theorem fixedContrast (k d r0 r1 : Rat) :
    r0*raw 1 k d+r1*raw 1 k (-d) = (r0+r1)*(k*k/2-d*d/4) := by
  dsimp [raw]
  grind

/-- T0=16, b=1/2, beta=1; the positive pin equation is cubed to avoid
introducing fractional powers in the finite kernel. -/
theorem pinBeforeEinstein :
    (2-1 : Rat)^3*2 = (1/2 : Rat)^3*16 ∧
    (3/2-1 : Rat)^3*(3/2) < (1/2 : Rat)^3*16 ∧
    (16-3/2 : Rat)-(16-2) = 1/2 := by decide +kernel

end LQG.Canonical.CubicDustLocalMaterialPinch
