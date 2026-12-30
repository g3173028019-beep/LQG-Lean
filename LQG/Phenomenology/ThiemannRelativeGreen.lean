import Std
/-! Real/complex field algebra at fixed spectral point for the exact
extension resolvent of the original LQC Liouville tape. Pole signs and
normalization matter: (H−z)⁻¹ is used and the physical future-clock
scattering ratio has the opposite trace-density sign. -/
namespace LQG.Phenomenology.TRRelativeGreen
open Std Lean.Grind
variable {C:Type} [Field C]

/-- Wronskian cancellation of Y; f and i index the separated endpoint
standing waves cos(wν−β)Y+sin(wν−β)J. -/
theorem kernel_difference (w j u y ti tf:C):
    (-w*j*(y+tf*u))-(-w*j*(y+ti*u))=(-w*(tf-ti))*j*u := by grind

/-- For a complex spectral parameter z=−ν² the actual trace coefficient
equals minus the logarithmic energy derivative of the perturbation
determinant, before any real-axis phase or winding choice. -/
theorem trace_log_derivative (w ν ti tf dν Vi Vf:C)
    (nz:(2:C)*ν≠0)(root:2*ν*dν= -1)
    (i:Vi= -w*ti*dν)(f:Vf= -w*tf*dν):
    (-w*(tf-ti))/(2*ν)= -(Vf-Vi) := by
  have eq:=Field.div_mul_cancel (x:=-w*(tf-ti)) nz
  grind

/-- A reciprocal pole at ν=b contributes correct −2b residue in
z=−ν², not 2b or a half projection. -/
theorem negative_pole (ν b d z:C)(pole:(ν-b)*d=1)(energy:z= -(ν*ν)):
    (z+b*b)*d= -(ν+b) := by grind

/-- At the vertical/nonvertical threshold the leading *trace*
of a 1/ν rank-one coefficient is −1/(2z). The matrix coefficient
at a fixed site has only the original square-root divergence. -/
theorem threshold_half (ν z d t:C)(pole:ν*d=1)(energy:z= -(ν*ν))
    (trace:2*ν*t=d):2*z*t= -1 := by grind

/-- Difference of the half-line Robin Green image coefficients.
Yukawa direct terms cancel identically in the relative kernel. -/
theorem relative_image (u a b ra rb:C)(ha:u+a≠0)(hb:u+b≠0)
    (ia:(u+a)*ra=u-a)(ib:(u+b)*rb=u-b):
    ra-rb=2*u*(1/(u+a)-1/(u+b)) := by
  have A:=Field.div_mul_cancel (x:=(1:C)) ha
  have B:=Field.div_mul_cancel (x:=(1:C)) hb
  grind
end LQG.Phenomenology.TRRelativeGreen
#print axioms LQG.Phenomenology.TRRelativeGreen.trace_log_derivative
#print axioms LQG.Phenomenology.TRRelativeGreen.relative_image
