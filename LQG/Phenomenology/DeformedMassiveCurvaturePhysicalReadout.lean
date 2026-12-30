import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.DeformedMassiveCurvaturePhysicalReadout

/-! Actual source equations give the curvature transfer with the
correct independent jets at scalar turnarounds and both bounce types.
The analytic ODE/Frobenius argument is in the associated note. -/

section Field
variable {R : Type} [Field R]

/-- Removing the background derivatives by exact background and
constraint equations yields the original curvature flux. -/
theorem curvature_derivative_cancellation
    (u ui H Hd up G4 O kappa delta psi w : R)
    (hui:u*ui=1)
    (hb:Hd=H^2-G4*O*u^2)
    (hc:u*w+(H*u-up)*delta-(u^2-kappa)*psi=0) :
    -H*psi+G4*O*u*delta+(Hd*ui-H*up*ui^2)*delta+H*ui*w
       = -H*kappa*ui^2*psi := by grind

theorem curvature_equation_coefficient
    (H Hi Hd u G4 O up ui : R)
    (hH:H*Hi=1) (hu:u*ui=1)
    (hb:Hd=H^2-G4*O*u^2) :
    Hd*Hi-2*up*ui-H-G4*O*u^2*Hi
      = -2*(H+up*ui-Hd*Hi) := by grind

/-- Scalar turnaround independent residue and regular coefficient
recover the two physical initial data. -/
theorem turnaround_jet_inverse
    (H Hi U Ui k ki delta w psi p r : R)
    (hH:H*Hi=1) (hU:U*Ui=1) (hk:k*ki=1)
    (hc:k*psi=U*delta)
    (hp:p=H*Ui*delta)
    (hr:r=psi+H*Ui*w+H^2*Ui*delta) :
    delta=U*Hi*p ∧
    w=U*Hi*(r-U*ki*(U*Hi*p)-H*p) := by grind

/-- Kinetic bounce kinetic-Hubble ratio, with the second derivative
fixed by background and scalar equation. -/
theorem kinetic_bounce_jet
    (G4 kappa u ui up psi delta r3 : R)
    (hu:u*ui=1)
    (hr:r3=2*G4*kappa*up*ui*psi+2*G4^2*kappa*u*delta) :
    r3-2*G4*kappa*up*ui*psi=2*G4^2*kappa*u*delta := by grind

/-- In the potential-dominated symmetric bounce, the cubic piece of
Psi is exactly cancelled by its matter-clock contribution. -/
theorem potential_bounce_cubic_cancel
    (G4 U w p3 q3 : R)
    (hp:3*p3= -G4*U*w)
    (hq:3*q3=G4*U*w) : 3*(p3+q3)=0 := by grind

theorem potential_bounce_fifth_jet
    (G4 U kappa w p3 c5 : R)
    (hp:3*p3= -G4*U*w)
    (hc:15*c5= -G4*kappa*p3) :
    45*c5=G4^2*kappa*U*w := by grind

/-- Indicial coefficients of R''+2 z'/z R' for z~s^alpha. -/
theorem curvature_indicial (p alpha : R) :
    p*(p-1)+2*alpha*p=p*(p-1+2*alpha) := by grind

theorem ordinary_turn_indicial (p : R) :
    p*(p-1)+2*p=p*(p+1) := by grind

theorem kinetic_bounce_indicial (p : R) :
    p*(p-1)-2*p=p*(p-3) := by grind

theorem potential_bounce_indicial (p : R) :
    p*(p-1)-4*p=p*(p-5) := by grind

end Field

#print axioms curvature_derivative_cancellation
#print axioms turnaround_jet_inverse
#print axioms potential_bounce_fifth_jet
end LQG.Phenomenology.DeformedMassiveCurvaturePhysicalReadout
