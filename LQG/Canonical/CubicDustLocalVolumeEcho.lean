import Std

/-! Algebra of a local volume/area Ramsey echo. The physical origin
is the true vacuum, and the two Wilson kicks each have finite range.
No response operator is postulated on a two-state dynamics. -/
namespace LQG.Canonical.CubicDustLocalVolumeEcho

structure Quad where
  re : Rat
  im : Rat
deriving DecidableEq
def phaseQuarter (z : Quad) : Quad := ⟨-z.im,z.re⟩
def baseMixed (z : Quad) := -2*z.re
theorem volumeQuarterReadsTrueSine (z : Quad) :
    baseMixed (phaseQuarter z)=2*z.im := by
  simp [baseMixed,phaseQuarter];grind

/-- The normalized four-shot combination is obtained by multiplying
this expression by 1/(4 ε²). All data depending on either pulse
alone cancel before any ε→0 operation. -/
def signs (pp pm mp mm : Rat) := pp-pm-mp+mm
theorem rejectOffsets (a f g h i j k : Rat) :
    signs (a+f+g+h+i+j+k) (a+f-g+h-i+j-k)
      (a-f+g-h+i+j-k) (a-f-g-h-i+j+k) = 4*k := by
  unfold signs;grind
/-- If a raw four-shot difference is ≥4d, at least one actual setting
has a signed probability shift ≥d. -/
theorem singleSetting (pp pm mp mm d : Rat) (h : 4*d≤signs pp pm mp mm) :
    d≤pp ∨ pm≤ -d ∨ mp≤ -d ∨ d≤mm := by
  unfold signs at h;grind
/-- Errors at two proper times: if the exact mixed response increases
by 2g, a finite-pulse change of at least g survives two remainder
bounds g/2. Applied after choosing the measurable sign. -/
theorem finiteSignal (a b da db e g : Rat) (h : 2*g≤a-b)
    (ha : a-e≤da) (hb : db≤b+e) (he : 2*e≤g) : g≤da-db := by grind
/-- Centered interval second moment is ε²/3. Each partial second
Taylor remainder gives ε²/6; taking the two square averages in
succession avoids any spurious mixed remainder term. -/
theorem squareAverageBudget (m e2 : Rat) :
    m*e2/6+m*e2/6=m*e2/3 := by grind
theorem unitCrownNormBudget : (8:Nat)^4=4096 := by decide

end LQG.Canonical.CubicDustLocalVolumeEcho
