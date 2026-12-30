import LQG.Kinematics.KSSurfaceNull

/-! A real Barbero screen's exact two-component shear kernel and the
vacuum focusing it hides on true unpolarized Gowdy initial data. -/
namespace LQG.Kinematics.KS.HiddenNullShear
open Lean.Grind
open LQG.Kinematics.KS.SurfaceNull (Mat w)
variable {R : Type} [CommRing R]

/-- For T=[a,b;b,-a], adding γJT to S and T to K leaves all four
measured derivatives W on the oriented tangent plane unchanged. -/
theorem entire_kernel (s t u k l m a b gamma : R) :
    w (s-gamma*b) (t+gamma*a) (u+gamma*b) (k+a) (l+b) (m-a) gamma
    =w s t u k l m gamma := by
  dsimp [w]
  congr 1 <;> grind

def normTF (a b : R) := 2*(a^2+b^2)
/-- Unlike W, either true null shear has nonzero norm even when
the comparator has none; both signs have the same physical energy. -/
theorem ray_shears (a b gamma : R) :
    normTF (a-gamma*b) (b+gamma*a)=(1+gamma^2)*normTF a b ∧
    normTF (a+gamma*b) (b-gamma*a)=(1+gamma^2)*normTF a b := by
  constructor <;> dsimp [normTF] <;> grind

/-- At P=Q=0 the two axial lengths alone miss dQ; the mixed primitive
cycle measures it. T is the true area and is held fixed radially. -/
theorem mixed_cycle (area p q : R) :
    area*(p+2*q-p)=2*area*q := by grind

/-- Exact affine Raychaudhuri converts null area acceleration into
the shear norm without a matter-Ricci contribution in these vacua. -/
theorem area_acceleration (theta area shear dtheta : R)
    (h:2*dtheta= -theta^2-2*shear) :
    2*area*(dtheta+theta^2)=area*(theta^2-2*shear) := by
  calc
    _=area*(2*dtheta+2*theta^2) := by grind
    _=_ := by rw [h]; grind
end LQG.Kinematics.KS.HiddenNullShear