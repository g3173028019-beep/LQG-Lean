import Std

namespace LQG.Canonical.CubicDustMaterialRod

structure Vec2 where
  y : Rat
  z : Rat
deriving Repr

def norm2 (v : Vec2) : Rat := v.y^2+v.z^2
def rot (c s : Rat) (v : Vec2) : Vec2 := ⟨c*v.y-s*v.z,s*v.y+c*v.z⟩
def diff (v w : Vec2) : Vec2 := ⟨v.y-w.y,v.z-w.z⟩
def twist (k : Rat) (v : Vec2) : Vec2 := ⟨-k*v.z,k*v.y⟩

theorem rotationMetric (c s : Rat) (v : Vec2) (ho : c^2+s^2=1) :
    norm2 (rot c s v) = norm2 v := by
  calc
    _=(c^2+s^2)*norm2 v := by simp [norm2,rot]; grind
    _=_ := by rw [ho]; grind

theorem screwChord (c s : Rat) (v : Vec2) (ho : c^2+s^2=1) :
    norm2 (diff (rot c s v) v) = 2*(1-c)*norm2 v := by
  calc
    _=(c^2+s^2-2*c+1)*norm2 v := by simp [norm2,rot,diff]; grind
    _=_ := by rw [ho]; grind

theorem materialShear (k : Rat) (v : Vec2) :
    norm2 (twist k v) = k^2*norm2 v := by simp [norm2,twist]; grind

/-- The true pullback of a spatial metric to the material x-rod.
The three offset terms are kept; replacing the metric by qxx alone
would delete the leading effect under helical shear. -/
def pullX (xx xy xz yy yz zz a b : Rat) :=
  xx+2*(xy*a+xz*b)+yy*a^2+2*yz*a*b+zz*b^2

theorem euclideanPull (a u v : Rat) :
    pullX (a^2) 0 0 (a^2) 0 (a^2) u v =
      a^2*(1+u^2+v^2) := by simp [pullX]; grind

/-- Determinant of the screw flow Jacobian, with arbitrary shear:
positive and unchanged, even when the material length grows. -/
theorem shearVolume (u v : Rat) :
    (1+u^2+v^2)*(1*1-0*0) - u*(u*1-v*0) + v*(u*0-v*1)=1 := by grind

/-- Uniform nonzero-rank zero-mode Gauss map at the expanding isotropic
reference. Its three adjoint columns are infinitesimal rotations. -/
theorem homogeneousGaussGram (x y z B : Rat) :
    (B*z)^2+(-B*y)^2+(-B*z)^2+(B*x)^2+
      (B*y)^2+(-B*x)^2=2*B^2*(x^2+y^2+z^2) := by grind

end LQG.Canonical.CubicDustMaterialRod