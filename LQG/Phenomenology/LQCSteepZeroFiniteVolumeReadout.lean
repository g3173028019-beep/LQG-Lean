import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQCSteepZeroFiniteVolumeReadout

/-! Exact normalization and finite-volume detector algebra for the
actual fixed-domain steep zero wave. Analytic mesh, error and
physical probability bounds are in the associated note. -/

section Field
variable {R : Type} [Field R]

/-- A log cell with length l carries the original weight 1/n
under the physical isometric embedding. -/
theorem lattice_cell_isometry
    (n ni l u a : R)
    (hn:n*ni=1)
    (ha:n*l*a^2=1) :
    l*(a*u)^2=ni*u^2 := by grind

theorem normalized_retained_mass
    (p q inv : R)
    (h:p+q=1) (hi:p*inv=1) :
    p*inv=1 ∧ (p*inv-p)=q := by grind

/-- Difference of an original retained conditional probability and
the complete probability has the exact discarded-mass form. -/
theorem detector_conditional_difference
    (p q inv a b : R)
    (h:p+q=1) (hi:p*inv=1) :
    a*inv-(a+b)=q*a*inv-b := by grind

theorem full_normalized_projector_overlap
    (p q overlap : R)
    (h:p+q=1) (ho:overlap^2=p) :
    1-overlap^2=q := by grind

theorem square_density_factorization
    (a b : R) : a^2-b^2=(a-b)*(a+b) := by grind

theorem conditional_normalized_difference
    (a b ai bi u v : R)
    (hia:a*ai=1) (hib:b*bi=1) :
    b*(u*ai-v*bi) = (b-a)*ai*u+(u-v) := by grind

end Field

#print axioms lattice_cell_isometry
#print axioms detector_conditional_difference
#print axioms full_normalized_projector_overlap
end LQG.Phenomenology.LQCSteepZeroFiniteVolumeReadout
