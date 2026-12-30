import Std.Tactic

/-! Curved planar vacuum screens: full signed lapse tests and true
tangential real connection versus spacetime chiral data. -/
namespace LQG.Kinematics.KS.TaubWilsonNormal
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Denominator-cleared principal tidal curvatures of the static
vacuum slice in units 1/(9x²): 4,-2,-2. -/
theorem static_curvature : (4:Int)-2-2=0 ∧ (4:Int)^2+(-2)^2+(-2)^2=24 := by decide

/-- True y holonomy uses the Euclidean length of (γ K_y, Γ_y);
the chiral trace uses instead the Lorentzian difference. -/
theorem tilt_norms (d ch sh gamma : R) (h:ch^2-sh^2=1) :
  (d*ch)^2+(gamma*d*sh)^2=d^2*(1+(1+gamma^2)*sh^2) ∧
  (d*ch)^2-(d*sh)^2=d^2 := by
  have hx : ch^2=1+sh^2 := by grind
  constructor
  · calc
      _ = d^2*ch^2+gamma^2*d^2*sh^2 := by grind
      _ = _ := by rw [hx]; grind
  · calc
      _ = d^2*(ch^2-sh^2) := by grind
      _ = _ := by rw [h]; grind

/-- On the static frame the two lapse derivatives of the self norm
are fixed by dk=d*rate, ddg=d*rate². This is where the Immirzi factor
enters; the chiral signed quadratic norm has vanishing second variation. -/
theorem normal_second (d v gamma : R) :
    2*(d*(d*v^2)+gamma^2*(d*v)^2)=2*d^2*(1+gamma^2)*v^2 ∧
    d*(d*v^2)-(d*v)^2=0 := by constructor <;> grind

def rotate (c s y z : R) := (c*y-s*z,s*y+c*z)
/-- One constant normal-axis gauge rotation matches BOTH true
tangential coefficients, not only their normalized traces. -/
theorem screen_rotation (k u v c s : R) (hc:c*k=v) (hs:s*k= -u) :
  rotate c s 0 k=(u,v) ∧ rotate c s (-k) 0=(-v,u) := by
  constructor <;> apply Prod.ext <;> dsimp [rotate] <;> grind

/-- Twice the static radius with identical physical torus lengths,
and the specific boost required to make every real tangential link match. -/
theorem calibrated_norm (z sh gamma : R) (h:(1+gamma^2)*sh^2=3) :
    z^2*(1+(1+gamma^2)*sh^2)=(2*z)^2 := by rw [h]; grind

end LQG.Kinematics.KS.TaubWilsonNormal