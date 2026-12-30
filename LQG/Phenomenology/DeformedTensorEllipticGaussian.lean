import Std

/-! Finite exact boundary-action and Gaussian transfer algebra for the
actual regular Omega-deformed tensor elliptic interval. -/
namespace LQG.Phenomenology.DeformedTensorEllipticGaussian
open Std Lean.Grind

theorem left_dtn (A B x y qL : Rat) (h : y=A*x+B*qL) :
    B*(-qL)=A*x-y := by grind

theorem right_dtn (A B C D x y qL qR : Rat)
    (hd : A*D-B*C=1) (hy : y=A*x+B*qL) (hq : qR=C*x+D*qL) :
    B*qR=D*y-x := by grind

theorem on_shell_action (A B D x y qL qR : Rat)
    (hL : B*(-qL)=A*x-y) (hR : B*qR=D*y-x) :
    B*(y*qR-x*qL)=A*x*x-2*x*y+D*y*y := by grind

theorem dtn_determinant_numerator (A B C D : Rat)
    (h : A*D-B*C=1) : A*D-1=B*C := by grind

theorem reflection_reverses_offdiag (A B C D : Rat) (h : A*D-B*C=1) :
    D*A-B*C=1 := by grind

theorem symmetric_kernel_det (A B C : Rat)
    (h : A*A-B*C=1) : A*A-1=B*C := by grind

theorem gaussian_eigenratio (alpha delta beta : Rat)
    (h : delta*delta=alpha*alpha-beta*beta) :
    (alpha+delta)*(alpha-delta)=beta*beta := by grind

theorem gaussian_output_exact (a b g out : Rat)
    (h : (a+g)*out=(a+g)*a-b*b) :
    (a+g)*(a-out)=b*b := by grind

-- Real/imaginary components of the turning-point complex Airy ratio,
-- written polynomially (no irrational constant assumed rational).
theorem airyratio_real (r : Rat) :
    (-r)*(1-r*r)-(-2*r)=r*(1+r*r) := by grind

theorem airyratio_imag (r : Rat) :
    (1-r*r)+(-r)*(-2*r)=1+r*r := by grind

theorem square_overlap (gamma u v : Rat)
    (h : u*u+v*v=gamma*gamma) :
    (gamma-u)^2+v*v=2*gamma*(gamma-u) := by grind

theorem normalized_overlap (u v : Rat)
    (h : u*u+v*v=1) :
    (1-u)^2+v*v=2*(1-u) := by grind

end LQG.Phenomenology.DeformedTensorEllipticGaussian
#print axioms LQG.Phenomenology.DeformedTensorEllipticGaussian.on_shell_action
#print axioms LQG.Phenomenology.DeformedTensorEllipticGaussian.square_overlap
