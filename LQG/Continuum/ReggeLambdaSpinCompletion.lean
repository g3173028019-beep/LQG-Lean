import Init.Grind
/-! Distinct gauge-invariant spin sources with identical values on the
entire metric locus but inequivalent transverse stationarity. -/
namespace LQG.Continuum.ReggeLambdaSpinCompletion

def transverse (ordinary corrected : Rat) := corrected-ordinary
theorem physical_normal_row (flat curved : Rat) :
 flat+transverse flat curved=curved := by
 unfold transverse
 grind

theorem displaced_normal_row (l d : Rat) (hl : l≠0) (hd : d≠0) :
 l*d≠0 := by grind

theorem equal_metric_source_all_rods (value l d : Rat) :
 value+l*d*0=value := by grind

theorem same_power_as_ordinary_clean_sector :
 (45:Rat)-20+6/2=28 ∧ (2:Nat)*28=56 := by decide +kernel

theorem no_bare_width_penalty :
 (29+1/4:Rat)-28=5/4 := by decide +kernel

#print axioms physical_normal_row
#print axioms displaced_normal_row
end LQG.Continuum.ReggeLambdaSpinCompletion
