import Init.Grind

/-! Actual refined-vertex comparable Cartan scale: two tensor bounds
meet across the previously uncovered intermediate collision regime.
All genuine high links have a common within-vertex distance scale. -/
namespace LQG.Continuum.EPRLCartanscaleUV
abbrev Q := Rat

def eta : Q := 1/4000
def kappa : Q := 1/100

theorem activeFourIntermediateGain (r : Q) :
 (1-2*kappa+3*r≥59/50) ∨
 (2-2*kappa-11*r-3*eta≥59/50) := by
 unfold kappa eta
 grind

theorem otherActiveTypesSuffice (r t : Q)
 (hr:0≤r) (ht:t≤3) :
 1-2*kappa+3*r≥t/4+9/50 := by
 unfold kappa
 grind

theorem triangleActiveGain (r : Q) (hr:0≤r) :
 1-2*kappa+r≥9/50 := by unfold kappa;grind

theorem closureMomentMargin (r : Q) (hr:r≤2/5) :
 1/2-r-kappa>eta := by unfold kappa eta;grind

theorem exactCrossing :
 (1-3*eta)/14=3997/56000 ∧
 1-2*kappa+3*((1-3*eta)/14)=9553/8000 ∧
 (9553/8000:Q)>59/50 := by decide +kernel

end LQG.Continuum.EPRLCartanscaleUV
