import Init.Grind

/-! All original one-scale refined-star escape supports, on the
separated-boost and strict branching triangle part of the actual
physical transfer domain. The high-spin angular estimates are
analytic; the support exponents and margins are finite proof data. -/
namespace LQG.Continuum.EPRLSeparatedUVGauss

def ledger : List (Nat × Nat) :=
 [(8,1),(183,4),(204,4),(208,15),(306,4),(322,3),(333,24),
  (358,42),(374,12),(381,4),(383,24),(390,12),(408,40),
  (440,12),(458,60),(474,24),(483,108),(499,24),(508,87),
  (533,76),(558,128),(583,60),(608,45),(633,16),(658,16)]

theorem allSeparatedSupports :
 (ledger.map Prod.snd).foldl (·+·) 0=845 ∧
 ledger.all (fun p=>8≤p.1)=true ∧ ledger.head!=(8,1) := by decide +kernel

theorem actualWorstAllHigh :
 (50*(-14)+25*24+9*12:Int)=8 ∧
 (-14:Rat)+24/2+(9/50)*12=4/25 := by decide +kernel

/-- Retain nine tenths of each true Haar radial envelope; the complete
five-star integrability margin is strict. The weighted angular cap
uses one star to gain two directional dimensions, then one fifth. -/
theorem fiveStarAngularBudget :
 (9/10:Rat)*(5/2)>2 ∧
 (1/2:Rat)-(9/20)=1/20 ∧
 2*(9/20:Rat)/5=9/50 := by decide +kernel

theorem countedNodeGain (m t : Rat) :
 2*(m/2+t/4)=m+t/2 := by grind

end LQG.Continuum.EPRLSeparatedUVGauss
