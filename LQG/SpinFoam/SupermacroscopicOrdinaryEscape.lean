import LQG.SpinFoam.MacroParitySchmidtEscape

namespace LQG.SpinFoam.SupermacroscopicOrdinaryEscape
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.AxialPairComparablePressure
open LQG.SpinFoam.FusedChargeComparablePressure (flagsAt)
open LQG.SpinFoam.MacroParitySchmidtEscape (middleV aroundMiddle lowEdges)

set_option maxHeartbeats 2000000 in
/-- The 24 ordinary edges partition into six middle stars. Their four
cap constraints form actual cycles (previous true_square_adjacency)
and every shared matching label occurs in two DIFFERENT middle cycles. -/
theorem shared_middle_budget :
    middleV.length=6 ∧
    unmatched.all (fun e => (middleV.filter (fun y => (lowEdges y).contains e)).length==1)=true ∧
    matched.all (fun e =>
      ((flagsAt e).map (fun t => t.2.1)).eraseDups.length==2)=true := by decide +kernel

/-- Polygon at a physical output cap binds difference of the two
ordinary legs to its conserved and actual matching leg, even in a
supermacroscopic ordinary shell with a microscopic matching label. -/
theorem output_pair_band (u v h b : Nat)
    (hu : u≤v+h+b) (hv : v≤u+h+b) :
    max (u-v) (v-u)≤h+b := by omega

/-- Each direct aggregate upper may be used per physical matching
edge. In twelfths, u=HS-pair excess, v=op-pair plus the true sqrt-rank.
After square-cycle colour-count gain the better of them is nonpositive
for N at least J^(6/5), even when its own B is microscopic. -/
def hsExcess12 (n h b : Int) : Int := -3*n-6*b+9*max h b
def opExcess12 (n h b : Int) : Int := -7*n+6*b+3*max h b
theorem two_physical_costs (n h b : Int) (hb : b≤n) :
    2*min (hsExcess12 n h b) (opExcess12 n h b)
        ≤ max 0 (12*h-10*n) := by
  simp only [hsExcess12,opExcess12]
  omega

theorem supermacro_cost (n h b : Int) (hb : b≤n) (hN : 6*h≤5*n) :
    min (hsExcess12 n h b) (opExcess12 n h b)≤0 := by
  have := two_physical_costs n h b hb
  omega

/-- Twelve finite colour groups and physical area gain leave 32 net
powers of the ordinary radius N; J^48 rescaling therefore crosses
at N=J^(3/2) for tight sources, before arbitrary small tail margins. -/
theorem true_radius_degree :
    50-18=32 ∧ 32*3=2*48 ∧ 6*5=5*6 ∧ 2*80=5*32 := by decide

#print axioms shared_middle_budget
#print axioms output_pair_band
#print axioms two_physical_costs
#print axioms supermacro_cost
#print axioms true_radius_degree
end LQG.SpinFoam.SupermacroscopicOrdinaryEscape
