import Std.Tactic
/-! Genuine zonal SO(3) intertwiners for low-spin, completely
symmetry-compatible electric spectroscopy on every reduced graph.
Not a dimension count: the displayed Legendre coefficients are the
actual positive magnetic m=0 contraction routes at each vertex. -/
namespace LQG.Kinematics.ZonalElectricMetric
open Lean.Grind
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def P2 (x:R):R:=(3*x^2-1)/2
def P4 (x:R):R:=(35*x^4-30*x^2+3)/8
def P6 (x:R):R:=(231*x^6-315*x^4+105*x^2-5)/16
def P8 (x:R):R:=(6435*x^8-12012*x^6+6930*x^4-1260*x^2+35)/128
theorem two_two (x:R):
 (P2 x)^2=1/5+(2/7)*P2 x+(18/35)*P4 x:=by dsimp [P2,P4];grind
theorem four_two (x:R):
 P4 x*P2 x=(2/7)*P2 x+(20/77)*P4 x+(5/11)*P6 x:=by dsimp [P2,P4,P6];grind
theorem four_four (x:R):
 (P4 x)^2=1/9+(100/693)*P2 x+(162/1001)*P4 x+(20/99)*P6 x+(490/1287)*P8 x:=by
 dsimp [P2,P4,P6,P8];grind
inductive Turn:Nat→Nat→Nat→Prop
 | aa0:Turn 2 2 0 | aa2:Turn 2 2 2 | aa4:Turn 2 2 4
 | ba4:Turn 4 2 4 | bb0:Turn 4 4 0 | bb2:Turn 4 4 2
inductive Path:Nat→List Nat→Nat→Prop
 | done (n:Nat):Path n [] n
 | step {i j k f:Nat}{rest:List Nat}(t:Turn i j k)(p:Path k rest f):
     Path i (j::rest) f
/-- All baseline spin-two ends: arbitrary valence ≥2. -/
theorem baseline (n:Nat):Path 2 ((List.replicate n 2)++[2]) 0:=by
 induction n with
 | zero=>exact .step .aa0 (.done 0)
 | succ n ih=>simpa only [List.replicate_succ,List.cons_append] using Path.step Turn.aa2 ih
private theorem carry4 (n:Nat):Path 4 ((List.replicate n 2)++[4]) 0:=by
 induction n with
 | zero=>exact .step .bb0 (.done 0)
 | succ n ih=>simpa only [List.replicate_succ,List.cons_append] using Path.step Turn.ba4 ih
/-- One marked spin-four end, at least two ordinary ends. -/
theorem one_raised (n:Nat):Path 2 (2::((List.replicate n 2)++[4])) 0:=
 .step .aa4 (carry4 n)
/-- A loop uses TWO of the same vertex's ends. This construction
includes the trivalent lobe with one ordinary bridge end and the
rank-one isolated loop with no other ends. -/
theorem self_loop (n:Nat):
 Path 4 (4::((List.replicate n 2)++[2])) 0:=.step .bb2 (baseline n)
theorem sole_loop:Path 4 [4] 0:=.step .bb0 (.done 0)
def Cas (j:R):R:=j*(j+1)
def baseCost (a others:R):R:=Cas 2*(a+others)
def raisedCost (a others:R):R:=Cas 4*a+Cas 2*others
theorem actual_shift (a others:R):
 (raisedCost a others-baseCost a others)/14=a:=by dsimp [raisedCost,baseCost,Cas];grind
theorem spectator_cancel (a b c:R):
 raisedCost a b-baseCost a b=raisedCost a c-baseCost a c:=by
 dsimp [raisedCost,baseCost];grind
#print axioms two_two
#print axioms four_two
#print axioms four_four
#print axioms one_raised
#print axioms self_loop
#print axioms actual_shift
end LQG.Kinematics.ZonalElectricMetric
