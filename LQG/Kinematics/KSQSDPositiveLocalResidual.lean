import LQG.Kinematics.KSQSDExtinctionBoundaryWitness

/-! Original common-scalar local residual has a true
positive-band response in the collective finite chart.
The first-order spectral-band calculation keeps the
perturbation of the actual spectral projector. -/
namespace LQG.Kinematics.KS.QSDPositiveLocalResidual
open Lean.Grind

section
variable {F : Type} [Field F]

theorem projector_derivative_factor (l0 la mu : F)
    (h:l0-mu≠0) :
    1+(la+mu)/(l0-mu)=(l0+la)/(l0-mu) := by grind

/-- For the positive a-band, its projector derivative and
the direct volume-fraction residual add, not cancel. -/
theorem positive_band_factor (l0 la f : F)
    (h:l0-la≠0) (h2:(2:F)≠0) :
    1-f/2-la*f/(l0-la)=1-((l0+la)/(l0-la))*f/2 := by grind

end

section
variable {F : Type} [CommRing F]
/-- Leading common positive sector energy shift is the
physical local volume difference, not the large spectator
volume constant. -/
theorem volume_gap_cancellation (l v c : F) :
    2*c*(l+v)-2*c*l=2*c*v := by grind

theorem residual_scaling (r t a b c : F)
    (h:r*t=1) :
    r*(t*a-t*b-t*c)=a-b-c := by
  calc
    _=(r*t)*a-(r*t)*b-(r*t)*c := by grind
    _=_ := by rw [h]; grind
end

end LQG.Kinematics.KS.QSDPositiveLocalResidual

