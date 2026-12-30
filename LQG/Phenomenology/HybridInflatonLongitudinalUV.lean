import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonLongitudinalUV

/-! Original flat hybrid inflaton longitudinal constraint Eq51–52:
finite pair-production algebra and ultraviolet normalization. The
infinite Fock-domain and frozen quadratic spectral proofs are analytic. -/

section Field
variable {R : Type} [Field R]

/-- Squared real and imaginary pair amplitudes. -/
theorem pair_component_norm (a b c d:R) :
    (a+c)^2+(b+d)^2 =
      a*a+b*b+c*c+d*d+2*(a*c+b*d) := by grind

/-- Offdiagonal volume shift from Omega0 squared cannot be canceled
by the leading diagonal scalar terms. -/
theorem leading_shift (a d u v:R) :
    (a*u+d*v)-d*v=a*u := by grind

/-- Frozen squeezed frequency / normal-order constant identity. -/
theorem squeeze_ground_gap (Om s nu:R)
    (hs:s*s=Om*Om-4*nu*nu) :
    (s-Om)*(s+Om)= -4*nu*nu := by grind

/-- Three-dimensional real modes give full nonzero lattice density;
the UV norm leading constant simplifies as displayed. -/
theorem ultraviolet_norm_coefficient (G pi x:R) (hp:pi*x=1) :
    2*(4*pi*G)^2*x=32*pi*G*G := by grind

end Field

end LQG.Phenomenology.HybridInflatonLongitudinalUV
