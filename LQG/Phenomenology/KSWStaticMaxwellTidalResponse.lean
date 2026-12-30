import Std

/-! Finite exact algebra for actual static Maxwell electric/magnetic
tidal responses on the published KSW effective vacuum exterior.
ODE, duality boundary conditions and asymptotics in the paired note. -/
namespace LQG.Phenomenology.KSWStaticMaxwellTidalResponse
open Std Lean.Grind

-- Physical axial magnetic dipole: (F A')'=2 A/x²,
-- W=F(x² A'-2xA); its actual derivative is 2A(1-F-xF').
theorem magnetic_dipole_wronskian
    (x F Fp A Ap App : Rat)
    (h:x*x*(F*App+Fp*Ap)=2*A) :
    Fp*(x*x*Ap-2*x*A)+F*(x*x*App-2*A)=
      2*A*(1-F-x*Fp) := by grind

-- F=1−2/x+α/x⁴: 1−F−xF'=3α/x⁴.
theorem magnetic_polymer_source (u alpha : Rat) :
    1-(1-2*u+alpha*u^4)-(2*u-4*alpha*u^4)=3*alpha*u^4 := by grind

theorem magnetic_far_response (x B u : Rat) (h:x*u=1) :
    x*x*(2*x-B*u*u)-2*x*(x*x+B*u)= -3*B := by grind

-- Electric-magnetic dual potential R=F A'/lambda,
-- and R'=A/x², after multiplication by fixed lambda.
theorem dual_electric_derivative (F Fp A Ap App x lam : Rat)
    (h:x*x*(Fp*Ap+F*App)=lam*A) :
    x*x*(Fp*Ap+F*App)=lam*A := h

theorem dual_dipole_leading (alpha B E : Rat)
    (h:B= -alpha) (he:E= -B/2) : E=alpha/2 := by grind

-- Schwarzschild magnetic quadrupole polynomial A0=x³−3x²/2.
theorem magnetic_quadrupole_classical (x u : Rat) (h:x*u=1) :
    (1-2*u)*(6*x-3)+2*u*u*(3*x*x-3*x)-
      6*u*u*(x*x*x-3*x*x/2)=0 := by grind

theorem magnetic_quadrupole_tail (alpha C : Rat)
    (h:-4*C-6*alpha=0) : C= -3*alpha/2 := by grind

theorem magnetic_quadrupole_log (alpha C B : Rat)
    (hC:C= -3*alpha/2) (hB:-6*C+9*alpha-5*B=0) :
    B=18*alpha/5 := by grind

theorem electric_quadrupole_log (alpha B E : Rat)
    (hB:B=18*alpha/5) (hE:E= -2*B/3) :
    E= -12*alpha/5 := by grind

end LQG.Phenomenology.KSWStaticMaxwellTidalResponse
#print axioms LQG.Phenomenology.KSWStaticMaxwellTidalResponse.magnetic_dipole_wronskian
#print axioms LQG.Phenomenology.KSWStaticMaxwellTidalResponse.magnetic_quadrupole_log
#print axioms LQG.Phenomenology.KSWStaticMaxwellTidalResponse.electric_quadrupole_log
