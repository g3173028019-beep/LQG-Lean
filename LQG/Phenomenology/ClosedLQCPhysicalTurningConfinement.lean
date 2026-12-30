import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ClosedLQCPhysicalTurningConfinement

/-! Original APSV physical turning confinement. Finite algebraic
ground-state transform and Jacobi path-cut identities are certified.
Infinite spectral estimates and exponential tail are analytic. -/

section Field
variable {R : Type} [Field R]

/-- Real-component Agmon identity on an actual weighted edge;
the imaginary component has the identical formula. -/
theorem agmon_edge_identity (a w z u v:R) :
    a*(z*v-w*u)^2-a*(v-u)*(z*z*v-w*w*u) =
      a*(z-w)^2*u*v := by grind

/-- Density conjugation and the symmetric edge product yield the
same kinetic expression used by the physical frequency operator. -/
theorem jacobi_cross_term (a w z u v:R) :
    2*a*(v-u)*(z*v-w*u) =
    a*(z+w)*(v-u)^2+a*(z-w)*(v*v-u*u) := by grind

/-- A positive constraint gap survives absorption of a weight cost. -/
theorem gap_absorption (g b x:R) :
    g*x-b*x=(g-b)*x := by grind

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem absorption_positive (g b x:R) (hg:b≤g) (hx:0≤x) :
    0≤g*x-b*x := by
  have h:0≤g-b := by grind
  have hp:=OrderedRing.mul_nonneg h hx
  grind

theorem edge_cauchy (u v:R) :
    2*u*v≤u*u+v*v := by
  have hs:0≤(u-v)*(u-v) := by
    by_cases h:0≤u-v
    · exact OrderedRing.mul_nonneg h h
    · have hh:0≤v-u := by grind
      have hp:=OrderedRing.mul_nonneg hh hh
      grind
  grind

/-- A fixed fractional margin inside the kinetic bounce threshold. -/
theorem bounce_margin (omega d k:R) (ho:0<omega)
    (hd:0<d) (hk:k≤d*omega) :
    (1-2*d)*omega+k≤(1-d)*omega := by
  grind

end OrderedField

end LQG.Phenomenology.ClosedLQCPhysicalTurningConfinement
