import LQG.Continuum.EPRLNativeConcreteReadoutLinear

/-! The cofactor chart derivative along a genuine nonlinear native
moving-rod curve is the same exact linear physical readout, by the
actual differential rule rather than a substitution of affine curves. -/
namespace LQG.Continuum.EPRLNativeIntrinsicRodReadout
noncomputable section
open Filter
open scoped Topology

theorem actual_intrinsic_curve_jet (R:ℝ→R6) (p:R6)
    (hp:∀ i,0<gramOfRods (R 0) i i) (hR:HasDerivAt R p 0) (s:Read) :
    HasDerivAt (fun t=>readValue s (R t)) (realReadout (R 0) p s) 0 :=
  ((read_diff (R 0) hp s).hasFDerivAt).comp_hasDerivAt 0 hR

theorem actual_intrinsic_component_curve_jet (R:ℝ→R6) (p:R6)
    (hp:∀ i,0<gramOfRods (R 0) i i) (hR:∀ i,HasDerivAt (fun t=>R t i) (p i) 0) (s:Read) :
    HasDerivAt (fun t=>readValue s (R t)) (realReadout (R 0) p s) 0 :=
  actual_intrinsic_curve_jet R p hp (hasDerivAt_pi.mpr hR) s

#print axioms actual_intrinsic_component_curve_jet
end
end LQG.Continuum.EPRLNativeIntrinsicRodReadout
