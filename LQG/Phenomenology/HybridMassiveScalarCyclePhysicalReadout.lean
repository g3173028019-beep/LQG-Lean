import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridMassiveScalarCyclePhysicalReadout

/-! Exact oscillator symplectic inversion, late-cycle readout and
positive linear-field amplitude diagnostic. Analytic tail/state
limits use the true massive hybrid mode solutions in the note. -/

section Field
variable {R : Type} [Field R]

theorem resonant_pair_coordinate_A
    (u up v vp A B q p m mi : R)
    (hw:u*vp-up*v=m) (hm:m*mi=1)
    (hq:q=u*A+v*B) (hp:p=up*A+vp*B) :
    (q*vp-p*v)*mi=A := by grind

theorem resonant_pair_coordinate_B
    (u up v vp A B q p m mi : R)
    (hw:u*vp-up*v=m) (hm:m*mi=1)
    (hq:q=u*A+v*B) (hp:p=up*A+vp*B) :
    (u*p-up*q)*mi=B := by grind

theorem oscillator_physical_Wronskian
    (a ai H u up v vp : R)
    (hi:a*ai=1) :
    a*(u*(ai*vp+H*v)-v*(ai*up+H*u))=u*vp-v*up := by grind

theorem positive_amplitude_constant
    (m c s L A : R) (h:c^2+s^2=1) :
    (-m*L*A*s)^2+m^2*(L*A*c)^2=m^2*L^2*A^2 := by grind

theorem cycle_weight_normalization
    (D Di L A S Hc : R) (hd:D*Di=1) (hh:3*Hc=2) :
    3*(Hc*D*L*A*S)*Di^2=2*Di*L*A*S := by grind

theorem physical_ratio_coefficient
    (D G pi r : R) (h:3*pi*G*D^2=1)
    (hr:3*D*r=2) :
    9*D^2*r^2=4 := by grind

end Field

#print axioms resonant_pair_coordinate_A
#print axioms oscillator_physical_Wronskian
#print axioms positive_amplitude_constant
end LQG.Phenomenology.HybridMassiveScalarCyclePhysicalReadout
