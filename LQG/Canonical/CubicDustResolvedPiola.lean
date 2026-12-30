import Std
namespace LQG.Canonical.CubicDustResolvedPiola
/-- Cubic Taylor coefficient of a product of odd and even factors. -/
def cub (a1 a3 b0 b2 : Rat) := a1*b2+a3*b0
/-- xz,yz,zx,zy coefficients, up to a common sine-phase sign. -/
def jet : Rat × Rat × Rat × Rat :=
  let a r w := cub 4 (-19/6) r w
  let c r w := cub 2 (-4/3) r w
  ((a 2 (-5/12)-4*c 1 (-1/12))/4,
   (-a 1 (-1/3)+c 2 (-5/12))/4,
   a 0 (1/4)/4,c 0 (-1/4)/4)
theorem cubic_jet : jet = (-1/2,1/4,1/4,-1/8) := by decide +kernel
def q (u v w z : Rat) := -u*w-v*z
theorem nonvanishing_quadratic (a : Rat) :
    q (-a/2) (a/4) (a/4) (-a/8) = 5*a*a/32 := by dsimp [q]; grind
theorem phase_pair (a c s : Rat) (h : c*c+s*s=1) :
    q (-a*c/2) (a*c/4) (a*c/4) (-a*c/8) +
    q (-a*s/2) (a*s/4) (a*s/4) (-a*s/8) =5*a*a/32 := by
  calc
    _ = (5*a*a/32)*(c*c+s*s) := by dsimp [q]; grind
    _ = _ := by rw [h]; grind
end LQG.Canonical.CubicDustResolvedPiola
