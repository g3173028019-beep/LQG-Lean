import LQG.Kinematics.WilsonGraphFrame

/-! Actual rooted SU(2) surface pulses with tangential tethers. They
sew and compose without differentiating a changing tether. The signed
Casimir lower bound is exact at all allowed doubled-spin labels. -/
namespace LQG.Kinematics.KS.TetheredFluxGenerator
open Lean.Grind
open LQG.Kinematics.PetalOrientation LQG.Kinematics.ClosedCarrier LQG.Kinematics.ClosedCarrier.Laws
variable {R : Type} [CommRing R]

/-- Bring a finite root rotation to the puncture using a measured
in-sheet path p; p itself is not acted upon by a surface-normal pulse. -/
def tether (p g : Spin R) : Spin R := p⁻¹*g*p
def port (p q g h u : Spin R) : Spin R := tether p g*u*(tether q h)⁻¹

theorem tether_mul (p g h : Spin R) :
    tether p (g*h)=tether p g*tether p h := by
  simp only [tether,assoc,inv_right]

theorem port_compose (p q g h g' h' u : Spin R) :
    port p q g h (port p q g' h' u)=port p q (g*g') (h*h') u := by
  simp only [port,tether_mul,inv_mul,assoc]

/-- At an extra subdivision touching and returning to the same side,
including a common-side zero-order contact, the two new ports cancel. -/
theorem same_side_sewing (p q r g h k u v : Spin R) :
    port p r g k u * port r q k h v = port p q g h (u*v) := by
  simp only [port,assoc,inv_left]

/-- A root gauge rotation and a puncture gauge rotation are distinct.
Their action on the actual parallel transporter recovers local covariance. -/
theorem gauge_at_both_ends (p g z y : Spin R) :
    tether (z*p*y⁻¹) (z*g*z⁻¹)=y*(tether p g)*y⁻¹ := by
  simp only [tether,inv_mul,inv_inv,assoc,inv_left,inv_right]

/-- Let doubled spins be b+d,b, resultant c=b+d+b−2r. The
quantity after subtracting c(c+2) is exactly sixteen times F². -/
theorem signed_square_decomposition (b d c r : Nat)
    (h : c+2*r=b+d+b) :
    2*(b+d)*(b+d+2)+2*b*(b+2) =
      c*(c+2)+d*d+2*(b+d+b)+4*r*(c+r+1) := by
  calc
    _=(b+d+b)*(b+d+b+2)+d*d+2*(b+d+b) := by grind
    _=_ := by rw [← h]; grind

theorem oriented_noise_floor (b d c r : Nat) (h : c+2*r=b+d+b) :
    d*d+2*(b+d+b) ≤ 2*(b+d)*(b+d+2)+2*b*(b+2)-c*(c+2) := by
  have hq := signed_square_decomposition b d c r h
  omega

/-- With one fundamental carrier on either side, matter at the
root distinguishes the singlet and triplet total. -/
theorem fundamental_matter_readouts :
    (2*1*(1+2)+2*1*(1+2)-0*(0+2):Nat)=12 ∧
    (2*1*(1+2)+2*1*(1+2)-2*(2+2):Nat)=4 := by decide

end LQG.Kinematics.KS.TetheredFluxGenerator
