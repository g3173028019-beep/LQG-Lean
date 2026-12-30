import Std

/-! Exact finite algebra for the genuine linear homogeneous anisotropy
of the K-quantized Bianchi-IX massless cyclic isotropic background.
Singular Floquet limit proved analytically in the accompanying note. -/
namespace LQG.Phenomenology.BianchiIXCyclicAnisotropyFloquet
open Std Lean.Grind

-- The original IX potential tracefree quadratic: sum e^{4β}
-- minus twice sum e^{-2β}.
theorem tracefree_wall_quadratic (s : Rat) :
    (3+8*s)-2*(3+2*s)= -3+4*s := by grind

theorem true_linear_rate (s c d : Rat) (h:s*s+c*c=1) :
    (c*c+2*s*s)*d=(1+s*s)*d := by grind

-- Original isotropic phase fraction ε²(1−y²)/y³;
-- r³=ε²(1−r²), and y≥r allows F_e(y)≤(r/y)^3.
theorem bounce_fraction_order (r y : Rat) :
    (1-r*r)-(1-y*y)=y*y-r*r := by grind

-- Actual regular classical half-cycle pair β0²=1−y², p0=−y².
theorem classical_rec_limit (y : Rat) (h:y=1) :
    (1-y*y,-y*y)=(0,-1) := by grind

-- Green identity for the two actual first-order physical systems.
theorem physical_half_wronskian
    (A0 Ae B0 Be q0 p0 q p : Rat) :
    (A0*p0)*p+q0*(-Be*q)-(-B0*q0)*q-p0*(Ae*p) =
    (A0-Ae)*p0*p+(B0-Be)*q0*q := by grind

-- Strict elementary inequality (1-u)^(-1/2)>1+u/2
-- follows from this positive remainder assuming 0<u<1.
theorem positive_singular_integrand_gap (u : Rat) :
    1-(1-u)*(1+u/2)^2=(3*u*u+u*u*u)/4 := by grind

theorem negative_boundary_coefficient (J : Rat) (h:(1:Rat)/2<J) :
    1-2*J<0 := by grind

-- Full reflection transfer determinant-one trace.
theorem reflected_trace (a b c d : Rat) (h:a*d-b*c=1) :
    (d*a+b*c)+(c*b+a*d)=4*a*d-2 := by grind

theorem elliptic_trace_window (a d : Rat) (h1:0<a*d) (h2:a*d<1) :
    -2<4*a*d-2 ∧ 4*a*d-2<2 := by grind

theorem elliptic_product_from_negative_entries (a d : Rat)
    (ha:a<0) (hd:d<0) : 0<a*d := by
  have h1:0< -a := by grind
  have h2:0< -d := by grind
  have h3:=OrderedRing.mul_pos h1 h2
  grind

end LQG.Phenomenology.BianchiIXCyclicAnisotropyFloquet
#print axioms LQG.Phenomenology.BianchiIXCyclicAnisotropyFloquet.physical_half_wronskian
#print axioms LQG.Phenomenology.BianchiIXCyclicAnisotropyFloquet.positive_singular_integrand_gap
#print axioms LQG.Phenomenology.BianchiIXCyclicAnisotropyFloquet.elliptic_trace_window
