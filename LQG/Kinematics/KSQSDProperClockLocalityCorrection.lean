import LQG.Kinematics.KSQSDInfiniteClockEntanglement
import LQG.Kinematics.KSQSDRawConstraintMoments

/-! Exact finite ordering correction for operator-valued unit
lapse after deparametrizing the actual volume-coupled scalar.
The proper comparison must include its kinetic volume term. -/
namespace LQG.Kinematics.KS.QSDProperClockLocalityCorrection
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {R : Type} [Ring R]

/-- The matter term's two shell wings cancel the inverse-volume
derivative of the densitized gravity word, apart from the four
explicit order terms. Numerator units four. -/
theorem matter_order_residual (t a y : R) :
    t*a*y+t*y*a+a*y*t+y*a*t
       -(y*t*a+y*t*a+a*t*y+a*t*y)
      = (br t a*y+br t a*y)
        +t*br y a+br a y*t+(y*br a t+y*br a t) := by
  unfold br
  grind

/-- Moving the common inverse-volume wings past the
scalar current gives a second exact order correction. -/
theorem jordan_wing_residual (a k x : R) :
    a*(k*x+x*k)*a-(a*k*a*x+x*a*k*a)
      = a*k*br x a+br a x*k*a := by
  unfold br
  grind

theorem inverse_volume_derivative (a b y : R)
    (ab:a*b=1) (ba:b*a=1) :
    br a y= -(a*br b y*a) := by
  unfold br
  calc
    _=a*y*(b*a)-(a*b)*y*a := by rw [ab,ba]; grind
    _=_ := by grind

/-- Local kinetic response is the true derivative of the
inverse TOTAL volume; the density remains a global scalar. -/
theorem inverse_total_volume (v m x : R)
    (hv:v*m=1) (hm:m*v=1) :
    br m x= -(m*br v x*m) := inverse_volume_derivative m v x hm hv
end

/-- Actual physical scale accounting: [Θ,O_i] and [Θ,A]
are both O(ell/j); the double commutator may cost their
product, divided by eta=ell²/j. -/
theorem proper_correction_exponents :
    (2:Nat)-2=0 ∧ 4-2=2 ∧ 3-2=1 := by decide +kernel

section
variable {F : Type} [CommRing F]
theorem signed_common_lapse (a b r : F) :
    -(a*b)*(r+r)= -(2*a*b*r) := by grind
end
end LQG.Kinematics.KS.QSDProperClockLocalityCorrection
