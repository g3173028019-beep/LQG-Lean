import Std
namespace LQG.Canonical.CubicDustPiolaShear
/-- This is the actual off-diagonal Hessian row pattern, normalized by
1024, for face integrals of the volume-preserving flat shear. -/
def qoff (xz yz zx zy : Rat) : Rat := -xz*zx-yz*zy
theorem local_energy (z a : Rat) :
    3*qoff (-75*z*a/1024) (11*z*a/1024) (28*z*a/1024) (-20*z*a/1024)
       =435*a*a*z*z/65536 := by dsimp [qoff]; grind
/-- Real sine samples shifted off all nodes give a strict branch everywhere. -/
def mode (j : Fin 6) : Int := match j.val with
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => -1
  | 4 => -2
  | _ => -1
theorem all_nonzero : ∀ j : Fin 6, mode j ≠ 0 := by decide +kernel
theorem second_moment :
    (mode 0)^2+(mode 1)^2+(mode 2)^2+(mode 3)^2+(mode 4)^2+(mode 5)^2=12 :=
  by decide +kernel
/-- Rank-one coordinate shear b=(2,−1,0) perpendicular to q=(1,2,0)
has exact unit Jacobian, not only a linearized volume condition. -/
theorem determinant (t : Rat) : (1+2*t)*(1-2*t)-(4*t)*(-t)=1 := by grind
end LQG.Canonical.CubicDustPiolaShear
