import Std.Tactic

/-! Actual hyperbolic target Fermi geometry and the conserved-charge
cancellation in the second-order unpolarized Gowdy metric response. -/
namespace LQG.Kinematics.KS.GowdyNormalBackreaction
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Physical target Fermi metric: P=u+log cosh(w),
Q=exp(-u)tanh(w); its exact differential sum is diagonal. -/
theorem fermi_metric (ch sh sc du dw : R)
    (h₁:ch*sc=1) (h₂:ch^2-sh^2=1) :
    (du+sh*sc*dw)^2+(-sh*du+sc*dw)^2 =
      ch^2*du^2+dw^2 := by
  have h₃ : sc^2*(1+sh^2)=1 := by
    calc
      sc^2*(1+sh^2)=(ch^2-sh^2+sh^2)*sc^2 := by rw [h₂]; grind only
      _=(ch*sc)^2 := by grind only
      _=1 := by rw [h₁]; grind only
  grind only

/-- Cleared by one power of areal time, the exact second-order
metric quadrature after fixing the longitudinal Noether charge. -/
theorem charge_backreaction (t v zt w2 wt2 wx2 C : R)
    (h:t*zt+v*w2=C) :
    2*v*t*zt+t^2*(wt2+wx2)+v^2*w2 =
      t^2*(wt2+wx2)-v^2*w2+2*v*C := by grind only

/-- First residual Frobenius coefficient after the true leading
singular kinetic/target-curvature terms cancel. -/
theorem singular_residual (nu c k2 : R)
    (h:4*(1-nu)*c= -k2) :
    (1-nu)*(k2-4*nu*c)=k2 := by grind only

end LQG.Kinematics.KS.GowdyNormalBackreaction
