import Std
namespace LQG.Canonical.CubicDustFlatVacuumDrift
def yz (d u v w : Rat) : Rat := d*(u*v-w)/16
def zy (d u v w : Rat) : Rat := d*(w-u*v)/16
theorem flat_yz : yz (1/2) (1/2) (3/8) (5/16) = (-1)/256 := by decide +kernel
theorem flat_zy : zy (1/2) (1/2) (3/8) (5/16) = 1/256 := by decide +kernel
example : -(yz (1/2) (1/2) (3/8) (5/16))*(zy (1/2) (1/2) (3/8) (5/16)) = 1/65536 := by decide +kernel
end LQG.Canonical.CubicDustFlatVacuumDrift
