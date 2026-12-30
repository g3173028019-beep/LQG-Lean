import Lean

/- The analytic application uses FourSpinLabelGap and CubicDustAtomicVolumeLimit,
   as recorded in the companion note; these arithmetic certificates do not import
   the entire dependency closure. -/

/-! Native four-valent cut volume: volume budget, forced bounded spin on
every positive-volume tetra, and geometric transport/measurement gaps.
The quantitative probability and optimal-transport arguments are analytical. -/
namespace LQG.Continuum.EPRLFixedScaleMetricResolution

theorem bestPairingBound (a b c d : Nat)
    (h₁ : b≤a) (h₂ : c≤b) (h₃ : d≤c) (poly : a≤b+c+d) :
    2*a≤3*min (a+d) (b+c) := by omega

theorem cutNumberBudget (n : Nat) (unit total : Rat)
    (hu : 0<unit) (h : (n:Rat)*unit≤total) :
    (n:Rat)≤total/unit := by
  have k := Rat.div_mul_cancel (a:=total) (show unit≠0 by grind)
  by_cases hn : (n:Rat) ≤ total/unit
  · exact hn
  · have hlt : total/unit < (n:Rat) := by grind
    have hh := Rat.mul_lt_mul_of_pos_right hlt hu
    grind

theorem activeLabelBound (spin lower volume scale budget : Rat)
    (hs : 0<scale) (hv : 0≤volume) (ht : volume≤budget)
    (h₀ : 1+2*spin/3≤lower) (h₁ : scale^2*lower≤16*volume^2) :
    scale^2*(1+2*spin/3)≤16*budget^2 := by
  have c := Rat.mul_nonneg ((show 0≤scale by grind)) ((show 0≤scale by grind))
  have t := Rat.mul_nonneg (show 0≤budget-volume by grind)
      (show 0≤budget+volume by grind)
  have u := Rat.mul_nonneg (show 0≤scale^2 by grind)
      (show 0≤lower-(1+2*spin/3) by grind)
  grind

theorem uncoveredMass (covered missing : Rat)
    (h : covered+missing=1) (hc : covered≤1/2) : 1/2≤missing := by grind

theorem transportBudget (r cost mass : Rat)
    (hr : 0≤r) (hm : 1/2≤mass) (bound : r*mass≤cost) :
    r/2≤cost := by
  have c:=Rat.mul_nonneg hr (show 0≤mass-1/2 by grind)
  grind

theorem measurableSeparation (target atom observed gap : Rat)
    (ht : target=gap/2) (ho : observed=0 ∨ atom≤observed)
    (ha : gap≤atom) : (gap/2≤target-observed ∨ gap/2≤observed-target) := by
  rcases ho with h|h <;> grind

end LQG.Continuum.EPRLFixedScaleMetricResolution
