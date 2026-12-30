import Std.Tactic

/-! Real homogeneous vacuum graviton moduli of a flat spatial three-torus.
There are five independent positive ADM shear directions. They are not
arbitrary auxiliary oscillators. Also check the actual Bianchi I vacuum
charges in principal extrinsic-curvature coordinates. -/
namespace LQG.Kinematics.TTCompactShearCone
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Diagonal shear coordinates are the two tracefree Cartan entries.
The three off-diagonal entries are independent homogeneous torus shapes.
This is twice the full DeWitt quadratic, with isotropic momentum m. -/
theorem all_five_shapes (m s t x y z : R) :
    2*((m+s+t)^2+(m-s+t)^2+(m-2*t)^2+2*(x^2+y^2+z^2))
        -((m+s+t)+(m-s+t)+(m-2*t))^2 =
      4*(s^2+x^2+y^2+z^2)+12*t^2-3*m^2 := by grind

/-- Inverse coordinate relations (no diagonal torus relabeling assumed).
Dividing the three linear identities by 3, 2, 6 recovers m, s, t. -/
theorem diagonal_chart (m s t : R) :
    ((m+s+t)+(m-s+t)+(m-2*t)=3*m) ∧
    ((m+s+t)-(m-s+t)=2*s) ∧
    ((m+s+t)+(m-s+t)-2*(m-2*t)=6*t) := by
  constructor
  · grind
  constructor <;> grind

/-- In a principal frame pi_i=k_i−tr K. The Hamiltonian cone in the
DeWitt momenta is exactly the homogeneous vacuum condition on K. -/
theorem adm_extrinsic_cone (a b c : R) :
    2*((a-(a+b+c))^2+(b-(a+b+c))^2+(c-(a+b+c))^2)
      -((a-(a+b+c))+(b-(a+b+c))+(c-(a+b+c)))^2 =
    2*(a^2+b^2+c^2-(a+b+c)^2) := by grind

/-- Multiply the actual lapse-one Bianchi I spatial Ricci equations
H_i' + H_i sum H_j by (1+eps tr(K)t)^2, where
H_i=eps*k_i/(1+eps tr(K)t). -/
theorem homogeneous_spatial_ricci_row (eps a b c : R) :
    -eps^2*a*(a+b+c)+(eps*a)*(eps*a+eps*b+eps*c)=0 := by grind

/-- The same denominator times minus Rtt is sum(H_i'+H_i²). -/
theorem homogeneous_time_ricci_row (eps a b c : R) :
    (-eps^2*a*(a+b+c)+(eps*a)^2)
      +(-eps^2*b*(a+b+c)+(eps*b)^2)
      +(-eps^2*c*(a+b+c)+(eps*c)^2) =
      eps^2*(a^2+b^2+c^2-(a+b+c)^2) := by grind

/-- Exact rescaled critical Fourier variable for width sigma at group
resolution T: if T=tau², P=u/tau and tau*sigma=b, then the exponent
depends only on u²-b²*r². Written with all denominators cleared. -/
theorem resolution_scale (tau p sig b u r : R) (hu:tau*p=u) (hb:tau*sig=b) :
    tau^2*(p^2-(sig*r)^2)=u^2-(b*r)^2 := by grind

#print axioms all_five_shapes
#print axioms adm_extrinsic_cone
#print axioms homogeneous_time_ricci_row
#print axioms resolution_scale
end LQG.Kinematics.TTCompactShearCone
