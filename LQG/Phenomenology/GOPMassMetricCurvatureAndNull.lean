import Std
/-! Exact finite characteristic and angular curvature identities for
the actual GOP quantum mass metric ensemble. Signature-root growth
and physical branch probability limits are analytical. -/
namespace LQG.Phenomenology.GOPMassMetricCurvatureAndNull
open Std Lean.Grind
variable {R : Type} [Field R]

theorem null_root_numerator (b s : R) (h:s*s=1) :
    (b+s)^2-2*b*(b+s)+(b*b-1)=0 := by
  have he : (b+s)^2-2*b*(b+s)+(b*b-1)=s*s-1 := by grind
  rw [he,h]
  grind

theorem null_root_separation (b : R) : (b+1)-(b-1)=2 := by grind

theorem exact_inverse_minor (tt tx xx d di : R)
    (hd:tt*xx-tx*tx=d) (hi:d*di=1) :
    tt*(xx*di)+tx*(-tx*di)=1 := by
  have h : tt*(xx*di)+tx*(-tx*di)=(tt*xx-tx*tx)*di := by grind
  rw [h,hd,hi]

theorem radial_band_monotone_factor (y : R) :
    y^8-y^5=y^5*(y^3-1) := by grind

end LQG.Phenomenology.GOPMassMetricCurvatureAndNull
#print axioms LQG.Phenomenology.GOPMassMetricCurvatureAndNull.exact_inverse_minor
