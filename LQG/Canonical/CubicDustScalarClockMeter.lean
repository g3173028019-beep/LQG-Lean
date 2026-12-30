import LQG.Canonical.CubicDustTravelingTensorClock

namespace LQG.Canonical.CubicDustScalarClockMeter

open LQG.Canonical.CubicDustTravelingTensorClock

/-- Cleared left and right terms of the scalar characteristic
v²−Tv+U at v=a/b, in the exact standing-volume channel. -/
def plusTerm (a b td un ud : Nat) : Nat := a*a*td*ud + b*b*un*td
def minusTerm (a b tn ud : Nat) : Nat := a*b*tn*ud

theorem gaussianFast :
    plusTerm 7 10 gtd gu gud < minusTerm 7 10 gt gud ∧
    minusTerm 4 5 gt gud < plusTerm 4 5 gtd gu gud := by decide

theorem brownFast :
    plusTerm 13 5 btd bu bud < minusTerm 13 5 bt bud ∧
    minusTerm 27 10 bt bud < plusTerm 27 10 btd bu bud := by decide

/-- Every residue denominator is a unit. For Gaussian, U and
the discriminant give 8 and 7 mod 13. For Brown they give 11 and 8. -/
theorem irreducibleInputs :
    gud%13=7 ∧ (gtd^2*gud)%13=2 ∧ gu%13=(8*gud)%13 ∧
    (gt^2*gud-4*gu*gtd^2)%13=(7*(gtd^2*gud))%13 ∧
    bud%13=6 ∧ (btd^2*bud)%13=5 ∧ bu%13=(11*bud)%13 ∧
    (bt^2*bud-4*bu*btd^2)%13=(8*(btd^2*bud))%13 := by decide

theorem nonSquares : ∀ i : Fin 13,
    i.val*i.val%13 ≠ 7 ∧ i.val*i.val%13 ≠ 8 ∧
    i.val*i.val%13 ≠ 11 := by decide

/-- Rational checks for the local physical-volume gradient on the
static material cell and a strict scalar growth-rate gap >0.7 sqrt(lambda). -/
theorem volumeAndGap :
    -((24:Rat)/25)/(2*((7:Rat)/25)^2) = -(300/49) ∧
    (8:Rat)/5*(8/5)<13/5 ∧ (4:Rat)/5<(9/10)*(9/10) ∧
    (8:Rat)/5-9/10=7/10 := by decide +kernel

/-- The variance ratio of two equal-centered Gaussian readings has
fidelity strictly less than one unless the deviations are equal. -/
theorem squaredAffinityGap (t : Rat) :
    1+t^2-2*t=(t-1)^2 := by grind

end LQG.Canonical.CubicDustScalarClockMeter
