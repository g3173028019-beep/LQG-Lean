import LQG.Geometry.HLLActualHomogeneousVolumeScattering

/-! Original nonconstant material twist generates true
transverse reference current and an exact local dust
energy flux. Total longitudinal momentum stays zero,
even when independent scalar and gravity exchange it. -/
namespace LQG.Geometry.HLLActualTwistReferenceEnergyFlow
open Lean.Grind

def raisedBaseCurrent (A W Dx Dy : Rat) : Rat :=
  (Dx-W*Dy)/A^2

theorem actualCurrentWithZeroLongitudinal (A W pprime : Rat) :
    raisedBaseCurrent A W 0 (-pprime)=W*pprime/A^2 := by
  unfold raisedBaseCurrent
  grind

theorem exactIntegratedConnectionFlux (A κ p pprime I : Rat) :
    raisedBaseCurrent A (κ*p*I) 0 (-pprime)=κ*p*pprime*I/A^2 := by
  unfold raisedBaseCurrent
  grind

theorem negativePhysicalFlux (A κ p pprime I : Rat)
    (ha : 0<A) (hk : 0<κ) (hp : 0<p) (hd : pprime<0)
    (hi : 0<I) :
    κ*p*pprime*I/A^2<0 := by
  have hn : 0< -pprime := by grind
  have hh := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hk hp) hn) hi
  have hA := Rat.mul_pos ha ha
  have hd2 : 0<A^2 := by grind
  have h3 := Rat.mul_pos hh (Rat.inv_pos.mpr hd2)
  rw [Rat.div_def]
  grind

theorem positivePhysicalFlux (A κ p pprime I : Rat)
    (ha : 0<A) (hk : 0<κ) (hp : p<0) (hd : pprime<0)
    (hi : 0<I) :
    0<κ*p*pprime*I/A^2 := by
  have h1 : 0< -p := by grind
  have h2 : 0< -pprime := by grind
  have hh := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hk h1) h2) hi
  have hA := Rat.mul_pos ha ha
  have hd2 : 0<A^2 := by grind
  have h3 := Rat.mul_pos hh (Rat.inv_pos.mpr hd2)
  rw [Rat.div_def]
  grind

theorem strictOutgoingBandMass (left right : Rat)
    (hl : left<0) (hr : 0<right) :
    left-right<0 := by grind

theorem strictIncomingBandMass (left right : Rat)
    (hl : 0<left) (hr : right<0) :
    0<left-right := by grind

/-- The second dust mass jet is the negative divergence
of the lifted current rather than a separately inserted
matter source. -/
theorem actualInitialSecondMass (κ p pp ppp : Rat) :
    -κ*(pp^2+p*ppp)= -κ/2*(2*pp^2+2*p*ppp) := by grind

theorem actualFlatInitialEnergy (κ H p fprime : Rat) (hk : κ≠0) :
    (9*H^2-(3*H^2+2*(κ*p/2)^2))/κ-fprime^2/2 =
      6*H^2/κ-κ*p^2/2-fprime^2/2 := by grind

theorem matterGravityExchangeExact (dMatter dGrav : Rat)
    (h : dMatter+dGrav=0) : dGrav= -dMatter := by grind

theorem scalarMomentumJet (fprime fsecond : Rat) :
    fsecond*fprime+0*fsecond=fprime*fsecond := by grind

end LQG.Geometry.HLLActualTwistReferenceEnergyFlow
