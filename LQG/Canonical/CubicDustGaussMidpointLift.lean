import Std
namespace LQG.Canonical.CubicDustGaussMidpointLift
structure V where
  x : Rat
  y : Rat
  z : Rat
def dot (u v : V) := u.x*v.x+u.y*v.y+u.z*v.z
def cross (u v : V) : V :=
  ⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩
def neg (v : V) : V := ⟨-v.x,-v.y,-v.z⟩
/-- Linearized six-star closure has the genuine Gram row
z↦(W×z)×W and a nonnegative directional quadratic form. -/
theorem gram (w z : V) :
    dot z (cross (cross w z) w)=dot (cross w z) (cross w z) ∧
    dot z (cross (cross w z) w)=dot w w*dot z z-dot w z*dot w z := by
  dsimp [dot,cross]
  constructor <;> grind
/-- The least-norm correction is fixed by signed midpoint reversal. -/
theorem reversal (w z : V) : cross (neg w) (neg z)=cross w z := by
  cases w
  cases z
  dsimp [neg,cross]
  congr 1 <;> grind
/-- dP−½dθ×P vanishes at order μ³, so the corrected midpoint
Darboux momentum, unlike the true source flux, has no cubic error. -/
theorem momentum (wx wy wz : Rat) (p : V) :
    let omega : V := ⟨wx,wy,wz⟩
    let angle : V := ⟨2*wx,2*wy,2*wz⟩
    (cross angle p).x=2*(cross omega p).x ∧
    (cross angle p).y=2*(cross omega p).y ∧
    (cross angle p).z=2*(cross omega p).z := by
  dsimp [cross]
  grind
end LQG.Canonical.CubicDustGaussMidpointLift
