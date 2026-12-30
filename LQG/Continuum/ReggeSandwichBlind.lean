import Init.Grind
/-! The six optical endpoint sensitivities A_+^2,A_+B_+,B_+^2,
A_-^2,A_-B_-,B_-^2 on a true smooth background with f(u)=u locally.
Rows are coefficients of degrees 0..5 from y''=±u y.
The optical shooting IFT and equivalence of scalar propagators are
analytic. This kernel rank test is deterministic. -/
namespace LQG.Continuum.ReggeSandwichBlind
abbrev IM := Array (Array Int)
def jet12 : IM := #[#[12,0,0,12,0,0],#[0,12,0,0,12,0],#[0,0,12,0,0,12],
 #[4,0,0,-4,0,0],#[0,3,0,0,-3,0],#[0,0,2,0,0,-2]]
def inv12 : IM := #[#[6,0,0,18,0,0],#[0,6,0,0,24,0],#[0,0,6,0,0,36],
 #[6,0,0,-18,0,0],#[0,6,0,0,-24,0],#[0,0,6,0,0,-36]]
def entry (a b : IM) (i j : Nat) := (List.range 6).foldl
 (fun x k => x+a[i]![k]!*b[k]![j]!) (0:Int)
def inverse (a b : IM) := (List.range 6).all (fun i => (List.range 6).all
 (fun j => entry a b i j == (if i=j then (144:Int) else 0)))
theorem both_true_optical_jet_inverses :
 inverse jet12 inv12=true ∧ inverse inv12 jet12=true := by decide +kernel
theorem common_symmetric_square (w v q dq d3 : Rat)
 (hp : d3=4*q*v+2*dq*w) (hm : d3= -4*q*v-2*dq*w) :
 d3=0 ∧ 2*q*v+dq*w=0 := by grind
/-- The tracefree optical Riccati trace is minus a sum of squares. -/
theorem optical_trace (q a b : Rat) : (q-a*a)+(-q-b*b)=-(a*a+b*b) := by grind
#print axioms both_true_optical_jet_inverses
#print axioms common_symmetric_square
end LQG.Continuum.ReggeSandwichBlind
