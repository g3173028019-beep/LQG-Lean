import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonRegularPhysicalMetricTurning
/-! Exact scalar-field source coefficients and true constrained metric
readout at kinetic and scalar-clock turning points; analytic evolution
and Fock-lattice limits in the accompanying derivation. -/

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem on_shell_mass_coefficients
    (H u M phi S : R) (hh:H^2=u^2+M*phi^2)
    (hS:S=M-(H^2+15*u^2+3*M*phi^2)/2) :
    2*S=2*M-4*H^2-12*u^2 := by grind

theorem scalar_acceleration_identity
    (H Hd M u ud udd phi S : R)
    (h1:Hd=H^2-3*u^2) (h2:ud= -2*H*u-M*phi)
    (h3:udd= -2*Hd*u-2*H*ud-M*u-2*H*M*phi)
    (h4:S=M-2*H^2-6*u^2) :
    udd= -S*u := by grind

theorem kinetic_mix_derivative
    (u ud wi gPrime h : R)
    (hg:gPrime= -6*u*ud*wi) (hh:h=3*u*ud*wi) :
    2*h= -gPrime := by grind

theorem actual_source_discriminant
    (x xi u ud S g h F : R)
    (hx:x*xi=1) (hg:g=1-3*u^2*xi)
    (hh:h=3*u*ud*xi) (hF:F=x+S-3*ud^2*xi) :
    x*(g*F-h^2)=(x-3*u^2)*(x+S)-3*ud^2 := by grind

theorem metric_first_derivative
    (x xi u ud udd S q p qd pd g h F zDer : R)
    (hx:x*xi=1) (hg:g=1-3*u^2*xi)
    (hh:h=3*u*ud*xi) (hF:F=x+S-3*ud^2*xi)
    (hu:udd= -S*u) (hq:qd=h*q+g*p) (hp:pd= -F*q-h*p)
    (hz:zDer=ud*p+u*pd-udd*q-ud*qd) :
    zDer= -x*u*q := by grind

theorem metric_configuration_identity
    (u ud xi q p qd g h z : R)
    (hg:g=1-3*u^2*xi) (hh:h=3*u*ud*xi)
    (hz:z=u*p-ud*q) (hq:qd=h*q+g*p) :
    u*qd=ud*q+g*z := by grind

theorem metric_second_derivative
    (x u ud q qd z zd zdd g : R)
    (hq:u*qd=ud*q+g*z)
    (h1:zd= -x*u*q) (h2:zdd= -x*(ud*q+u*qd)) :
    u*zdd=2*ud*zd-x*u*g*z := by grind

theorem barycentric_metric_mass
    (H Hd u x : R) (h:Hd=H^2-3*u^2) :
    Hd+H^2+x-3*u^2=x+2*Hd := by grind

theorem kinetic_turn_readout
    (q p qd qdd g1 g2 : R)
    (h1:2*qd= -g1*q)
    (h2:qdd= -g2*q/2-g1*qd/2+g1*p) :
    4*qdd=(g1^2-2*g2)*q+4*g1*p := by grind

theorem initial_chart_reconstruction
    (q p qdd g1 invG1 g2 : R)
    (hi:g1*invG1=1)
    (h:4*qdd=(g1^2-2*g2)*q+4*g1*p) :
    p=invG1*(qdd+(2*g2-g1^2)*q/4) := by grind

theorem simultaneous_metric_readout
    (u v ud p q z : R) (h:u*v=1) (hz:z=u*p-ud*q) :
    p=v*(z+ud*q) := by grind

theorem scalar_turn_third_jet
    (u ud udd q qd qdd p w2 g h S z zd zdd zddd : R)
    (hu:u=0) (hudd:udd= -S*u) (hg:g=1) (hh:h=0)
    (hq:qd=h*q+g*p) (hz:z=u*p-ud*q)
    (h1:zd= -w2*u*q) (h2:zdd= -w2*(ud*q+u*qd))
    (h3:zddd= -w2*(udd*q+2*ud*qd+u*qdd)) :
    z= -ud*q ∧ zd=0 ∧ zdd=w2*z ∧ zddd= -2*w2*ud*p := by
  exact ⟨by grind,by grind,by grind,by grind⟩

theorem actual_mode_bogoliubov_frequency
    (w wi D C S g F Omega : R)
    (hw:w*wi=1) (hg:g=1-D*wi^2)
    (hF:F=w^2+S-C*wi^2) (ho:2*Omega=w*g+F*wi) :
    2*Omega=2*w+(S-D)*wi-C*wi^3 := by grind

theorem actual_mode_bogoliubov_offdiag
    (w wi D C S g F off : R)
    (hw:w*wi=1) (hg:g=1-D*wi^2)
    (hF:F=w^2+S-C*wi^2) (ho:2*off=w*g-F*wi) :
    2*off= -(S+D)*wi+C*wi^3 := by grind

theorem metric_variance_at_scalar_turn
    (u ud qVar pVar covariance e wInv V : R)
    (hu:u=0) (hV:V=9*e^2*wInv^4*(u^2*pVar+ud^2*qVar-2*u*ud*covariance)) :
    V=9*e^2*ud^2*wInv^4*qVar := by grind

end Field

#print axioms scalar_acceleration_identity
#print axioms actual_source_discriminant
#print axioms metric_first_derivative
#print axioms scalar_turn_third_jet
end LQG.Phenomenology.HybridInflatonRegularPhysicalMetricTurning
