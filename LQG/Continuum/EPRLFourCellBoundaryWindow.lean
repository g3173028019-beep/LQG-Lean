import Init.Grind

namespace LQG.Continuum.EPRLFourCellBoundaryWindow

/-! Decimal endpoints below are integer-replay receipts for a true 197×197
coherently glued Lorentzian EPRL Hessian, not inserted universal parameters.
This leaf checks sign, physical source conversion, and the observable contrast
of that enclosure. See the accompanying directed fixed-point replay for the
geometry, two-jets and residual certificate. -/

def scale : Rat := 100000000000000
def Dlo : Rat := 353819139406 / scale
def Dhi : Rat := 353819139407 / scale
def Ilo : Rat := 323784941764 / scale
def Ihi : Rat := 323784941765 / scale
def Wlo : Rat := 314505901694 / scale
def Whi : Rat := 314505901695 / scale

theorem sourceCalibration (D : Rat) :
    2*D*(4/3 : Rat)^2*(1/2 : Rat)^2=8*D/9 := by grind

theorem strictDampingAndPhase : 0 < Dlo ∧ Dlo < Dhi ∧
    0 < Ilo ∧ Ilo < Ihi ∧ 0 < Wlo ∧ Wlo < Whi := by decide +kernel

theorem sourceBounds (D : Rat) (lo : Dlo ≤ D) (hi : D ≤ Dhi) :
    Wlo < 8*D/9 ∧ 8*D/9 < 314505901696/scale := by
  unfold Dlo Dhi Wlo scale at *
  grind

def odd7 (x : Rat) : Rat :=
  1-x+x^2/2-x^3/6+x^4/24-x^5/120+x^6/720-x^7/5040
def even8 (x : Rat) : Rat := odd7 x+x^8/40320

/-- The classical alternating-series bounds for exp at the two rational
endpoints imply a genuinely resolved contrast, below one half. -/
theorem contrastFifteen : 0 < 225*Wlo ∧ 225*Whi < 1 ∧
    49280/100000 < odd7 (225*Whi) ∧
    even8 (225*Wlo) < 49282/100000 := by decide +kernel

theorem phaseFifteen (t : Rat) (lo : Ilo ≤ t) (hi : t ≤ Ihi) :
    64756/100000 < 225*8*t/9 ∧ 225*8*t/9 < 64758/100000 := by
  unfold Ilo Ihi scale at *
  grind

end LQG.Continuum.EPRLFourCellBoundaryWindow
