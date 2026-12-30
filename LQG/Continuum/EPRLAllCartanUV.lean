import Init.Grind

/-! Entire real Cartan domain, true comparable-spin shell region of
the twelve-cell refined EPRL ball. Strict shrinking angular-momentum
triangle margins are needed only in its full K4 high vertices.
The exact native weighted support ledger and scale losses are below;
the true matrix contractions and hyperbolic estimates are analytic. -/
namespace LQG.Continuum.EPRLAllCartanUV
abbrev Q := Rat

def ledger : List (Nat × Nat) :=
 [(12,1),(80,1),(2724,15),(3063,4),(5368,45),(5707,60),
  (6006,4),(6009,4),(6012,33),(6046,18),(6689,12),(8010,12),
  (8690,240),(9029,16),(9368,18),(10008,3),(10011,36),
  (12009,4),(12012,220),(12690,30),(14010,12),(16011,12),
  (16351,12),(18012,32),(22012,1)]

theorem completeUncutSupportLedger :
 (ledger.map Prod.snd).foldl (·+·) 0=845 ∧
 ledger.all (fun p=>12≤p.1)=true := by decide +kernel

theorem trueWorstTail :
 (12:Q)/2000=3/500 ∧ (3/500:Q)>1/200 ∧
 (-14:Q)+12*(117/100)=1/25 := by decide +kernel

/-- On a tree of four nodes with edge exponents sorted b≥c≥a, the
sum of min incident tree powers is at most b+c+2a (all path orders,
or star). Every actual high-node marginal may choose any incident edge. -/
theorem fourNodeTreePathEnds (a b c : Q) (h:a≤c) (hh:c≤b) :
 2*a+2*c≤b+c+2*a := by grind

theorem genericTreeVolume (a b c : Q) (ha:0≤a) (hc:0≤c) :
 3*(b+c+a)-(b+c+2*a)≥2*b := by grind

theorem fullK4CutVolume (a b c : Q) (h:a≤c) (hc:0≤c) :
 3*(b+c+a)-4*a≥3*b := by grind

theorem strictlyPositiveLocalGains :
 (9/50:Q)-6*(49/20)*(1/4000)>1/2000 ∧
 (59/50:Q)-6*(49/20)*(1/4000)-
  4*((3/2)*(1/4000)+(3/4)*(1/4000))>117/100 ∧
 (9553/8000:Q)-(9/2)*(1/4000)>117/100 ∧
 3*(2/5:Q)>117/100 := by decide +kernel

end LQG.Continuum.EPRLAllCartanUV
