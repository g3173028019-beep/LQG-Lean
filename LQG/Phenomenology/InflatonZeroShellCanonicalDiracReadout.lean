import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.InflatonZeroShellCanonicalDiracReadout

/-! Actual undensitized source wave-channel exact energy-preserving
scalar transition and physical zero-shell readout. Infinite spectral
transport and domain statements are analytic in the accompanying note. -/

section Field
variable {R : Type} [Field R]

/-- Two scalar oscillator levels are changed with compensating
longitudinal momenta at exactly the same real constraint energy. -/
theorem shell_compensating_momentum
    (c Ek El pk pl E : R)
    (hk:4*Ek-c*pk^2=4*E)
    (hl:4*El-c*pl^2=4*E) :
    c*(pk^2-pl^2)=4*(Ek-El) := by grind

theorem actual_shell_speed (c Ek p v : R)
    (he:4*Ek=c*p^2)
    (hv:2*v= -c*p) :
    4*v^2=4*c*Ek := by grind

theorem energy_weight_relation
    (c Ek E p j : R)
    (he:4*Ek-c*p^2=4*E)
    (hj:2*j=c*p) :
    4*j^2=4*c*(Ek-E) := by grind

theorem weighted_level_transport
    (s si t ti w u z : R)
    (hs:s*si=1) (ht:t*ti=1)
    (hz:z=s*w*ti*u) :
    si*z=w*(ti*u) := by grind

theorem exact_two_level_energy
    (E f g V11 V12 V21 V22 : R) :
    E*(V11*f+V12*g)=V11*(E*f)+V12*(E*g) ∧
    E*(V21*f+V22*g)=V21*(E*f)+V22*(E*g) := by grind

end Field

#print axioms shell_compensating_momentum
#print axioms actual_shell_speed
#print axioms weighted_level_transport
end LQG.Phenomenology.InflatonZeroShellCanonicalDiracReadout
