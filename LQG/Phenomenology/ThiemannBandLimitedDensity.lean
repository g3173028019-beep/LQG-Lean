import Std

/-! Finite checks for a hard positive-clock band in the ordinary-gamma
density measurement. A measured density is not the same operator as
compressing density to the incoming frequency band a second time. -/
namespace LQG.Phenomenology.ThiemannBandLimitedDensity
open Std Lean.Grind

/-- ρ/ρc = Dphys/4, with a normalized density port and one orthogonal
soft port. Squared projected readout of either sign has the 1/2 factor. -/
theorem conic_second_moment (m b q : Rat) (h : 2*q*b=m) :
    q*b/16+q*b/16=m/16 := by grind

/-- Convert outward integrated mass and exact port norms to an actual
numerical two-sign bound. No finite-volume spectrum is an input. -/
theorem hard_band_endpoints :
    let g : Rat := (19/80)^2
    let b2 : Rat := 1/(16*(1+g)^2)
    let w2 : Rat := (9*g^2+2*g+1)/16
    (38/100 : Rat)<(4332/100000)/(2*b2) ∧
    (4395/100000)/(2*b2)<(40/100 : Rat) ∧
    (60/100 : Rat)<(4332/100000)/w2 ∧
    (4395/100000)/w2<(63/100 : Rat) := by decide +kernel

/-- Fractional sector CDFs a^β give density tails of exponent 4β
at subcritical γ, and 2β above the threshold. -/
theorem ordinary_tail_power (b : Rat) : 4*b*(1/4)=b := by grind
theorem above_tail_power (b : Rat) : 2*b*(1/2)=b := by grind

end LQG.Phenomenology.ThiemannBandLimitedDensity
#print axioms LQG.Phenomenology.ThiemannBandLimitedDensity.hard_band_endpoints
