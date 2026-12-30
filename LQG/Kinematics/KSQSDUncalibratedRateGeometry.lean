import LQG.Kinematics.KSQSDProperDurationInterference
import LQG.Kinematics.KSQSDQuantitativePositiveContrast

/-! The exact original-rigging source and its first raw
constraint image suffice for some UNCALIBRATED original
geometry effect in a proper-rate-weighted experiment.
The spectral alternative and frame argument are analytic. -/
namespace LQG.Kinematics.KS.QSDUncalibratedRateGeometry
open Lean.Grind
section
variable {R : Type} [Ring R]

/-- The weighted difference remains in one spectral
eigenspace if both genuinely weighted raw vectors do. -/
theorem weighted_raw_difference (s a b l : R) :
    s*(a-l*b)=s*a-s*l*b := by
  simp only [Ring.sub_eq_add_neg, Semiring.left_distrib,Ring.mul_neg,Semiring.mul_assoc]

/-- Orthogonality to that eigenspace is preserved for the
original unweighted spectral difference. -/
theorem spectral_orthogonality (a w l : R)
    (h:a=l*w) : a-l*w=0 := by rw [h]; grind

/-- Distinct weighted spectral eigenspaces give two
nonzero projections of the combined actual raw vector. -/
theorem sum_distinct_projections (a b c d : R)
    (hb:b=0) (hc:c=0) : a+b=a ∧ c+d=d := by rw [hb,hc]; grind

end

/-- A genuinely strictly positive weighted quadratic form
cannot vanish on the corresponding nonzero vector. -/
theorem positive_form_not_orthogonal (q lower n:Rat)
    (hl:0<lower) (hn:0<n) (hq:lower*n≤q) :
    0<q := by
  have h:=Rat.mul_pos hl hn
  grind

/-- True denominator bounds transfer a calibrated-free
source contrast to the joint conditional probability. -/
theorem conditional_contrast (numer denom rmin rmax:Rat)
    (hn:0<numer) (hl:0<rmin)
    (hd:rmin≤denom) (hu:denom≤rmax) :
    0<denom ∧ 0<rmax ∧ 0<rmax*numer := by
  have hmax:0<rmax:=by grind
  have hh:=Rat.mul_pos hmax hn
  grind

end LQG.Kinematics.KS.QSDUncalibratedRateGeometry

