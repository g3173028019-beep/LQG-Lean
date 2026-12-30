import LQG.SpinFoam.ArbitraryExtremeFiniteMatching
import LQG.SpinFoam.ArbitraryMiddleFiniteMatching

/- Exact finite counts and norm-exponent arithmetic for the original
   finite-J mixed radial sector with no simultaneously hot matched ends. -/
namespace LQG.SpinFoam.OneHotEndMixedRadial
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.MacroParitySchmidtEscape (middleV aroundMiddle lowEdges)
open LQG.SpinFoam.ArbitraryExtremeFiniteMatching (extremeV atV)

def lowNeighbours (c : Nat) : List Nat := nodes.filter (fun x => rank x==1 && inc x c)
def highNeighbours (c : Nat) : List Nat := nodes.filter (fun x => rank x==3 && inc c x)

set_option maxHeartbeats 2500000 in
/-- At each true square, every low neighbour is joined to BOTH high
neighbours by a genuine matched side. Thus a set with no hot matched
edge can occupy at most two neighbours, and no flag is counted twice. -/
theorem true_middle_rectangle :
  middleV.all (fun c =>
    (lowNeighbours c).length==2 && (highNeighbours c).length==2 &&
    (aroundMiddle c).length==4 && (lowEdges c).length==4 &&
    (lowNeighbours c).all (fun x => (highNeighbours c).all (fun z =>
      matched.contains (x,z) && (aroundMiddle c).contains (x,c,z))) &&
    (lowEdges c).all (fun ed =>
      ((aroundMiddle c).filter (containsEdge ed)).length==2))=true ∧
  extremeV.all (fun v => (matched.filter (atV v)).length==3 &&
         (unmatched.filter (atV v)).length==3)=true := by decide +kernel

/-- Doubled logarithm of the price of the actual matched half faces and
the square root of the conditional output count, after the two true rim
edges at the central sites have been used. O(1) polygon slack is absorbed
in the analytic constants. -/
theorem matched_band_not_full_rank (h b x : Int) (hp : h≤max b x) :
  h-b+min (min b h) x ≤ x := by omega

/-- A common hot ordinary output occurs in TWO true flags. The product
of the two inverse square roots leaves an inverse first power even when
the two spin paths cancel down to their smallest allowed dimension. -/
theorem hidden_ordinary_power (d : Int) : (-d)+(-d)+d = -d := by omega

/-- Collect all terms from one physically large middle with k hot
neighbours. Expression is doubled for integral arithmetic. -/
theorem middle_raw_score (k : Int) :
  4+(4-k)-2*k-5*(4-2*k) = -12+7*k := by omega

theorem no_or_one_hot_middle (k : Int) (hk : 0≤k ∧ k≤1) :
  -12+7*k ≤ -5 := by omega

/-- At two hot neighbours there is a potential plus one middle power.
Both actual ordinary output bands narrow when this middle is much
larger than its endpoint extreme. Paying half an extreme per edge
eliminates the positive middle power without assuming equal scales. -/
theorem two_hot_middle (x z y : Int) :
  2*y + min 0 (x-y) + min 0 (z-y) ≤ x+z := by omega

/-- Each actual extreme occurs in exactly three matched pairs. The
radial weight/count and three possible middle subsidies still leave
one full inverse extreme dimension per true dyadic variable. -/
theorem actual_extreme_surplus (x : Int) :
  -3*(3*x)+4*x+3*x = -2*x := by omega

theorem far_middle_exit_budget :
  24*12+30+36+24+12+18+16+12+48=484 ∧
  484+100<6*100 ∧
  288+24+30+12+12+12+12+6+28<500 := by decide

#print axioms true_middle_rectangle
#print axioms matched_band_not_full_rank
#print axioms hidden_ordinary_power
#print axioms middle_raw_score
#print axioms two_hot_middle
#print axioms actual_extreme_surplus
#print axioms far_middle_exit_budget
end LQG.SpinFoam.OneHotEndMixedRadial
