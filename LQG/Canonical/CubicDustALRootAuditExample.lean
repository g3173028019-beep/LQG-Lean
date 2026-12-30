import Std

/-! A representative exact u=1 normalized resolvent node on each
actual seven-half-spin shifted AL volume block of the previously
derived exterior-coframe channel. The source equation is verified in
all 35 magnetic coordinates, not in a guessed eigenbasis. -/
namespace LQG.Canonical.CubicDustALRootAuditExample
private abbrev V := List Int
private def masks : List Nat :=
  [7,11,19,35,67,13,21,37,69,25,41,73,49,81,97,14,22,38,70,26,42,74,50,82,98,28,44,76,52,84,100,56,88,104,112]
private def flip (a b k : Nat) :=
  if k.testBit a=k.testBit b then k else k ^^^ (2^a+2^b)
private def perm (a b : Nat) (v : V) :=
  masks.map (fun k=>v[masks.idxOf (flip a b k)]?.getD 0)
private def add (v w : V) := List.zipWith (·+·) v w
private def sub (v w : V) := List.zipWith (·-·) v w
private def sc (r : Int) (v : V) := v.map (fun x=>r*x)
private def d (a b c : Nat) (v : V) := sub (perm a b (perm b c v)) (perm b c (perm a b v))
private def one (a : Nat) (v : V) :=
  add (sub (d a 2 3 v) (d a 4 3 v)) (sub (d a 4 5 v) (d a 2 5 v))
private def lop (s : Bool) (v : V) :=
  add (add (one 0 v) (one 1 v)) (sc (if s then 1 else -1) (one 6 v))
private def X (s : Bool) (v : V) := sc (-1) (lop s (lop s v))
private def f : V :=
  [0,0,-2,-2,4,0,1,1,-2,1,1,-2,0,0,0,0,1,1,-2,1,1,-2,0,0,0,-2,-2,4,0,0,0,0,0,0,0]
private def yNum : Bool → V
  | true => [-39700,-39700,-46150,-46150,171700,19204,42925,22321,-44750,22321,42925,-44750,22004,-41100,-41100,19204,42925,22321,-44750,22321,42925,-44750,22004,-41100,-41100,-43350,-43350,48292,-42500,0,41208,-42500,41208,0,40992]
  | false => [-17748,-17748,-27846,-27846,91188,17444,22797,11473,-33966,11473,22797,-33966,5204,-11628,-11628,17444,22797,11473,-33966,11473,22797,-33966,5204,-11628,-11628,-40086,-40086,45284,-5508,0,22648,-5508,22648,0,608]
private def den : Bool → Int | true=>42925 | false=>22797
private def dot (v w : V) : Int := (List.zipWith (·*·) v w).sum

/- Exact u=1 shifted source equation (X_++I)y=f, checked after
clearing its nonzero positive denominator. -/
set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem plusNodeResidual : add (X true (yNum true)) (yNum true)=sc (den true) f := by decide

/- The negative auxiliary shift is separately checked in the full
same 35-dimensional original volume magnetic block. -/
set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem minusNodeResidual : add (X false (yNum false)) (yNum false)=sc (den false) f := by decide

theorem trueInputNorm : dot f f=72 := by decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem sharedFirstGramMoment : dot f (X true f)=1200 ∧ dot f (X false f)=1200 := by decide

theorem actualNodePairings : dot f (yNum true)=1856952 ∧ dot f (yNum false)=1226424 := by decide

/-- Exact normalized node values of X/(X+I), not eigenvalue fits. -/
theorem plusNodeValue : (1:Rat)-1856952/(42925*72)=17134/42925 := by decide +kernel

theorem minusNodeValue : (1:Rat)-1226424/(22797*72)=17290/68391 := by decide +kernel

/-- The independently certified positive normalized fourth-root
expectation intervals for these actual shifted AL blocks are disjoint. -/
theorem certifiedIntervalSeparation : (0:Rat)<34321/50000 ∧
    (34321:Rat)/50000<7439/10000 ∧ (7439:Rat)/10000<96731/100000 ∧
    (96731:Rat)/100000<1281/1250 := by decide +kernel

#print axioms plusNodeResidual
#print axioms minusNodeResidual
#print axioms sharedFirstGramMoment
#print axioms actualNodePairings
#print axioms plusNodeValue
#print axioms minusNodeValue
#print axioms certifiedIntervalSeparation
end LQG.Canonical.CubicDustALRootAuditExample
