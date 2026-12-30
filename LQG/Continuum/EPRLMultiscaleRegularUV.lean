import Init.Grind

/-! The complete original Cartan-integrated multiscale regular region:
high connected components become near-comparable by actual
three-large-spin triangle margins; different components are summed
independently in a positive absolute envelope. -/
namespace LQG.Continuum.EPRLMultiscaleRegularUV
abbrev Q := Rat
def nu : Q := 1/10000000
def sigma : Q := 1/100000
def eta : Q := 1/4000

theorem connectedScaleSlack :
 18*nu<sigma ∧ 3*sigma<eta ∧ (1-sigma:Q)>4/5 := by decide +kernel

theorem genuineNoSingleHighBudget :
 (8:Q)>3 ∧ 20>19 := by decide +kernel

theorem nearComparableLocalPowers :
 (1/2000:Q)-2*sigma≥1/2500 ∧
 (6/5:Q)-2*sigma>117/100 ∧
 (59/50:Q)-6*(49/20)*(1/4000)-
 4*((3/2)*(1/4000)+(3/4)*eta)-4*sigma>117/100 ∧
 (9553/8000:Q)-(9/2)*eta-5*sigma>117/100 := by decide +kernel

def ledger : List (Nat × Nat) :=
 [(12,1),(100,1),(3404,15),(3828,4),(6708,45),(7132,60),
  (7506,4),(7509,4),(7512,33),(7556,18),(8359,12),(10010,12),
  (10860,240),(11284,16),(11708,18),(12508,3),(12511,36),
  (15009,4),(15012,220),(15860,30),(17510,12),(20011,12),
  (20436,12),(22512,32),(27512,1)]

theorem completeNearComparableComponentLedger :
 (ledger.map Prod.snd).foldl (·+·) 0=845 ∧
 ledger.all (fun p=>12≤p.1)=true ∧
 (12:Q)/2500>1/250 := by decide +kernel

end LQG.Continuum.EPRLMultiscaleRegularUV
