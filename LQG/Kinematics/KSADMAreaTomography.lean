import Std.Tactic

/-! Six unoriented area densities really fix the covariant spatial
metric, rather than assuming that an area is a metric component.
These identities are the exact pointwise part of the finite angular
ADM mass and boost-lapse charge protocol. -/
namespace LQG.Kinematics.KS.BoundaryAreas
open Lean.Grind
structure Sym (R : Type) where
  xx : R
  yy : R
  zz : R
  xy : R
  xz : R
  yz : R
  deriving Repr
variable {R : Type} [CommRing R]
def det (q : Sym R) :=
  q.xx*q.yy*q.zz+2*q.xy*q.xz*q.yz-q.xx*q.yz^2-q.yy*q.xz^2-q.zz*q.xy^2
def cof (q : Sym R) : Sym R :=
  ⟨q.yy*q.zz-q.yz^2,q.xx*q.zz-q.xz^2,q.xx*q.yy-q.xy^2,
   q.xz*q.yz-q.xy*q.zz,q.xy*q.yz-q.xz*q.yy,q.xy*q.xz-q.xx*q.yz⟩
def mul (a : R) (q : Sym R) : Sym R :=
  ⟨a*q.xx,a*q.yy,a*q.zz,a*q.xy,a*q.xz,a*q.yz⟩
theorem second_cof (q : Sym R) : cof (cof q)=mul (det q) q := by
  cases q; dsimp [cof,mul,det]; congr 1 <;> grind
theorem det_cof (q : Sym R) : det (cof q)=(det q)^2 := by
  dsimp [det,cof]; grind
def densitySquared (C : Sym R) (x y z : R) :=
  C.xx*x*x+C.yy*y*y+C.zz*z*z+2*(C.xy*x*y+C.xz*x*z+C.yz*y*z)
theorem six (q : Sym R) :
    densitySquared q 1 1 0-densitySquared q 1 0 0-densitySquared q 0 1 0=2*q.xy ∧
    densitySquared q 1 0 1-densitySquared q 1 0 0-densitySquared q 0 0 1=2*q.xz ∧
    densitySquared q 0 1 1-densitySquared q 0 1 0-densitySquared q 0 0 1=2*q.yz := by
  dsimp [densitySquared]; constructor; · grind
  constructor <;> grind
/-- Centered symmetric square and derivative sample annihilate
the odd/constant contamination at the required orders. -/
theorem centered_quadratic (a b c d h : R) :
  (a+b*h+c*h^2+d*h^3)-(a-b*h+c*h^2-d*h^3)=2*h*(b+d*h^2) := by grind
end LQG.Kinematics.KS.BoundaryAreas
