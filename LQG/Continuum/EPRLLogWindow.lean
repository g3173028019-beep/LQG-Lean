import Init.Grind

namespace LQG.Continuum.EPRLLogWindow

/-- The two actual preparation exponents at the same geometry have very
different values even though the underlying independent-spin action is identical. -/
def squeezedLo : Rat := 314505901694/100000000000000
def squeezedHi : Rat := 314505901695/100000000000000
def coherentLo : Rat := 16158475121944/100000000000000
def coherentHi : Rat := 16158475121945/100000000000000
theorem oneHundredLogWindow :
 3145/10000 < 100*squeezedLo ∧ 100*squeezedHi<3146/10000 ∧
 16158/1000 < 100*coherentLo ∧ 100*coherentHi<16159/1000 :=
 by decide +kernel
theorem orderCanDominate (requested dim : Nat) :
   requested + dim < 2*(requested+dim+1) := by omega
theorem rescaledCubicBudget :
 (1/2:Rat)-3*(1/24:Rat)=3/8 ∧ 0<(3/8:Rat) := by decide +kernel

end LQG.Continuum.EPRLLogWindow
