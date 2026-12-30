import Init.Grind
/-! Two external tetrahedral metric determinants recover the local boost
square; all four original cell contributions remove eight independent
transverse developments from the oriented meridian readout. -/
namespace LQG.Continuum.EPRLReggeBoundaryMeridianInversion

def gram (z t : Rat) : Rat := z^2-t^2

theorem recoverSpatialNumerator (z t a : Rat) :
  gram z t + a^2 - gram (z-a) t = 2*a*z := by
  unfold gram
  grind

theorem recoverBoostSquare (z t a : Rat) :
  (gram z t + a^2 - gram (z-a) t)^2 -
    (2*a)^2*gram z t = (2*a*t)^2 := by
  unfold gram
  grind

theorem fourSignedIncrements (e₁ e₂ e₃ e₄ k : Rat) :
  -(e₂+e₁) - (e₃-e₂) + (e₄+e₃) +
    (e₁+2*k-e₄) = 2*k := by grind

theorem intrinsicMirror (z t : Rat) : gram z (-t)=gram z t := by
  unfold gram
  grind

theorem fourNonzeroOffsets :
  (17/12:Rat)≠0 ∧ (-1/3:Rat)≠0 ∧ (7/12:Rat)≠0 ∧ (1/2:Rat)≠0 := by
  decide +kernel

end LQG.Continuum.EPRLReggeBoundaryMeridianInversion
