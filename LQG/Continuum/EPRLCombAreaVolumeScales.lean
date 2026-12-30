import LQG.Continuum.EPRLCombRareVolumeMeasure

/-! Two genuinely distinct finite-observable scales in
the original positive comb: a nonzero-volume excursion
needs an internal transition, while a positive area
excursion can reverse an endpoint atom directly. Exact
strict spectral base comparison. -/
namespace LQG.Continuum.EPRLCombAreaVolumeScales
abbrev Q := Rat

theorem strictEndpointProduct
 (a b r:Q) (ha:0<a) (hb:0<b) (hab:a≤b)
 (hr:0<r) (hr1:r<1) :
 a*b*r<b*b := by
 have hp : 0<a*b := Rat.mul_pos ha hb
 have hrest : 0<1-r := by grind
 have hmul := Rat.mul_pos hp hrest
 have hdiff : 0≤(b-a)*b := Rat.mul_nonneg (by grind) (by grind)
 grind

theorem strictVolumeVersusAreaBase
 (a b r betaArea:Q) (ha:0<a) (hb:0<b)
 (hr:0<r) (hr1:r<1)
 (hA:a*a≤betaArea) (hB:b*b≤betaArea) :
 a*b*r<betaArea := by
 by_cases h:a≤b
 · have hh:=strictEndpointProduct a b r ha hb h hr hr1
   grind
 · have h':b≤a := by grind
   have hh:=strictEndpointProduct b a r hb ha h' hr hr1
   grind

/-- Positive physical area appears on either genuine
nonzero endpoint of a spine transition. Volume at the
selected triple-grasp requires both these legs nonzero. -/
theorem nonzeroAreaAtEitherEnd (a b:Q)
 (ha:0≤a) (hb:0≤b) (h:0<a ∨ 0<b) :
 0<(a+b)/2 := by
 cases h <;> grind

theorem originalAreaMomentReference (m:Nat) (hm:16≤m) :
 7≤m-5-4 := by omega

end LQG.Continuum.EPRLCombAreaVolumeScales
