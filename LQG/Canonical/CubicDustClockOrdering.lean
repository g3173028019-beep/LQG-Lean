import Std
namespace LQG.Canonical.CubicDustClockOrdering
def metricSlope (H B C x y z : Rat) := 2*(H*(x^2+y^2+z^2)+2*B*x*y+2*C*x*z)
theorem transverse (H b J s c : Rat) (hs : c^2+s^2=1) :
    metricSlope H (b*s) (b*c) 0 (-J*c) (J*s)=2*H*J^2 := by
  calc
    _=2*H*J^2*(c^2+s^2) := by unfold metricSlope; grind
    _=_ := by rw [hs]; grind
structure Kick where
  x : Rat
  p : Rat
  c : Rat
def mul (a b : Kick) : Kick := ⟨a.x+b.x,a.p+b.p,a.c+b.c+a.p*b.x⟩
def inv (a : Kick) : Kick := ⟨-a.x,-a.p,-a.c+a.p*a.x⟩
def loop (a b : Kick) : Kick := mul (mul (mul a b) (inv a)) (inv b)
theorem true_four_pulse (a b : Kick) : (loop a b).x=0 ∧ (loop a b).p=0 ∧
    (loop a b).c=a.p*b.x-b.p*a.x := by
  dsimp [loop,mul,inv]
  constructor
  · grind
  · constructor <;> grind
end LQG.Canonical.CubicDustClockOrdering
