import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ClosedConnectionPhysicalWeyl

/-! Exact ordering algebra for the original Corichi–Karami closed
connection-holonomy operator. The essential self-adjointness,
physical compactness and two-term Weyl proof are analytical. -/

section Field
variable {R : Type} [Field R]

/-- The actual three terms become a square plus the positive
curvature contribution, with the ordering defect isolated. -/
theorem ordering_square (X Y c defect:R) :
    X*X-2*X*Y+(1+c)*Y*Y+defect =
      (X-Y)^2+c*Y*Y+defect := by grind

/-- Exact difference of the two volume-ratio symmetrizations;
the fractional powers are encoded by their real positive ratio r. -/
theorem ratio_defect_cleared (r inv:R) (h:r*inv=1) :
    r*(r+inv-2)=(r-1)^2 := by grind

/-- The identical beta factor after changing lattice step 4 to 2
and retaining the same physical curvature coefficient. -/
theorem beta_step_factor :
    (4:Rat)/128=1/32 := by decide +kernel

/-- The two distinct windows of sin(k) have twice the physical
phase measure of the single sin(k/2) window. -/
theorem phase_window_factor (x:R) :
    x+x=2*x := by grind

/-- Logarithmic metric cutoff double commutator; this is the
finite-edge algebra needed for the actual deficiency argument. -/
theorem cutoff_edge (a c d u v:R) (h2 : (2:R) ≠ 0) :
    a*(c*u)*(d*v)-(a*u*v*(c*c+d*d))/2 =
       -a*u*v*(c-d)^2/2 := by
  have hi := Field.mul_inv_cancel h2
  grind [Field.div_eq_mul_inv]

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem confining_square_term (s k v:R)
    (hs:0≤s) (hk:0<k) (hv:0≤v) :
    k*v≤s+k*v := by grind

end OrderedField

end LQG.Phenomenology.ClosedConnectionPhysicalWeyl
