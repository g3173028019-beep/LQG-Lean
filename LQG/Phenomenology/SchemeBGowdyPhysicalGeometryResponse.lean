import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeBGowdyPhysicalGeometryResponse

/-! Exact original continuum-clock transverse geometry coefficient
algebra. The real quantum derivative, Duhamel and endpoint joint
spectral laws are analytical in the accompanying note. -/

section Field
variable {R : Type} [Field R]

theorem transverse_canonical_change
    (s t S D u w U V : R)
    (hS:S=s+t) (hD:D=s-t)
    (hU:2*U=u+w) (hV:2*V=u-w) :
    2*(s*u+t*w)=2*(S*U+D*V) := by grind

theorem scalar_clock_phase (s t S D : R)
    (hS:S=s+t) (hD:D=s-t) :
    4*s*t=S^2-D^2 := by grind

/-- Source physical log-triad clock coefficients on negative S. -/
theorem geometry_clock_coefficient
    (S si A B di a b : R)
    (hs:S*si=1)
    (ha:a= -A*di*si)
    (hb:b= -B*di*S) :
    a*S= -A*di ∧ b*si= -B*di := by grind

theorem exact_relative_geometry_rate
    (S si D r r0 v v0 : R)
    (hs:S*si=1)
    (h:2*(v-v0)= -(r-r0)*D*si) :
    2*S*(v-v0)= -(r-r0)*D := by grind

theorem physical_affine_source_terms
    (a b H0 Hint tau ti S si D F dF : R)
    (ht:tau*ti=1) (hs:S*si=1)
    (hf:4*F=4*a*tau*H0+4*b*ti*Hint+S-D^2*si)
    (hd:4*dF= -4*a*tau*H0+4*b*ti*Hint+S+D^2*si) :
    4*(dF-F)= -8*a*tau*H0+2*D^2*si := by grind

theorem source_critical_scaling
    (a ai b delta tau : R)
    (hi:a*ai=1) (hab:2*a*b=1)
    (h:2*delta=a*tau) :
    4*b*delta=tau := by grind

theorem universal_log_volume_coefficient
    (b S si B di v : R)
    (hs:S*si=1) (hb:b= -B*di*S)
    (hv:2*v=b*si) :
    2*v= -B*di := by grind

end Field

#print axioms transverse_canonical_change
#print axioms geometry_clock_coefficient
#print axioms universal_log_volume_coefficient
end LQG.Phenomenology.SchemeBGowdyPhysicalGeometryResponse
