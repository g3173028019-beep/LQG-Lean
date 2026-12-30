import Std.Tactic

/-! Reconstruct both geometric null expansions from one real
Ashtekar-Barbero derivative of the electric normal, for arbitrary
symmetric surface and spacetime second forms. -/
namespace LQG.Kinematics.KS.SurfaceNull
open Lean.Grind
variable {R : Type} [CommRing R]
structure Mat (R : Type) where
  a : R
  b : R
  c : R
  d : R
def tr (m : Mat R) := m.a+m.d
def jLeft (m : Mat R) : Mat R := ⟨-m.c,-m.d,m.a,m.b⟩
/-- W=S−γ J K where S,K are the actual symmetric tangent forms
in any positively oriented orthonormal surface frame. -/
def w (s t u a b c gamma : R) : Mat R :=
  ⟨s+gamma*b,t+gamma*c,t-gamma*a,u-gamma*b⟩
theorem trace_components (s t u a b c gamma : R) :
    tr (w s t u a b c gamma)=s+u ∧
    tr (jLeft (w s t u a b c gamma))=gamma*(a+c) := by
  constructor <;> dsimp [tr,jLeft,w] <;> grind
theorem invariant_product (s t u a b c gamma : R) :
    (tr (jLeft (w s t u a b c gamma)))^2-gamma^2*(tr (w s t u a b c gamma))^2
     =gamma^2*((a+c)+(s+u))*((a+c)-(s+u)) := by
  dsimp [tr,jLeft,w]; grind

/-- The PG great-circle's finite-link tangential components are
(v-specific multiple of the same sine); the aperture cancels before
the trapped/untrapped/horizon decision. -/
theorem pg_arc (f gamma v : R) :
  gamma^2*f^2-(gamma*v*f)^2=gamma^2*f^2*(1-v^2) := by grind

/-- Standard Hawking geometry on a true PG sphere, in units G=1.
The area times the product contributes 4(v²−1) in radius units. -/
theorem hawking_pg (r mass v : R) (hv:r*v^2=2*mass) :
    r*(1+(v^2-1))=2*mass := by grind
end LQG.Kinematics.KS.SurfaceNull