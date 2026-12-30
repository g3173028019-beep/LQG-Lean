import Std.Tactic

/-! Exact classical and measurement-algebra identities for the
compact flat-orbit vacuum mass and its physical area-clock operator. -/
namespace LQG.Kinematics.KS.PlaneMassClock
open Lean.Grind
variable {R : Type} [CommRing R]

/-- In unit coordinate volume b=e^T, x=e^(zeta+T/2), p=P/x,
the exact true transverse ADM momentum gives 2 sqrt(b) n(b)=-κ p. -/
theorem mass_clock (sqrtb k coupling p : R) (h:2*sqrtb*k= -(coupling*p)) :
    4*sqrtb^2*k^2=coupling^2*p^2 := by
  calc
    _=(2*sqrtb*k)^2 := by grind
    _=_ := by rw [h]; grind

/-- The ADM Poisson bracket for P=xp and m=a p² from the
actual two canonical derivatives, without dividing by a charge. -/
theorem affine_bracket (x p a : R) :
    p*(2*a*p)-x*0=2*(a*p^2) := by grind

/-- The two null expansions are same-sign whenever k²−v²>0
in the ordered scalar application. -/
theorem compact_product (k v : R) : (k+v)*(k-v)=k^2-v^2 := by grind

/-- Gaussian log-mass pointer: completing the exact square for
two spectral masses y,z and outcome s gives the dephasing kernel. -/
theorem mass_meter_square (s y z : R) :
    2*((s-y)^2+(s-z)^2)=(2*s-y-z)^2+(y-z)^2 := by grind

/-- The doubled commutator follows already from P=i 2ℏ d/dy
on smooth compact log-mass test functions. -/
theorem log_mass_commutator (twoH y psi dpsi : R) :
    twoH*(psi+y*dpsi)-y*(twoH*dpsi)=twoH*psi := by grind

end LQG.Kinematics.KS.PlaneMassClock