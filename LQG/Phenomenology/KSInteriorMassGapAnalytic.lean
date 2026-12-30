import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.KSInteriorMassGapAnalytic

/-! Exact finite factorization of original Zhang et al. Schwarzschild
interior mass fibre and scalar inequalities underlying the mass-gap
and accumulating-shell analytical result. -/

section Field
variable {R : Type} [Field R]

theorem constraint_square (b m l v : R) :
    b^2+2*m*l*b+v=(b+m*l)^2+v-(m*l)^2 := by grind

theorem half_bound_square (b m l:R) :
    2*(b^2+2*m*l*b)-b^2+4*(m*l)^2=(b+2*m*l)^2 := by grind

theorem source_diagonal (n γ d : R) :
    (n+1)^2+(1+4*d^2*γ^2)*n^2 =
      2*n^2+2*n+1+4*d^2*γ^2*n^2 := by grind

theorem actual_large_n_gap (n γ d:R) :
    (n+1)^2+(1+4*d^2*γ^2)*n^2-2*n^2 =
      2*n+1+4*d^2*γ^2*n^2 := by grind

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem positive_link_suppression (x m l:R)
    (hx:0≤x) (hm:0<m) (hl:0<l) (hb:4*x≤m*l) :
    x<m*l := by
  have h := OrderedRing.mul_pos hm hl
  grind

end OrderedField

end LQG.Phenomenology.KSInteriorMassGapAnalytic
