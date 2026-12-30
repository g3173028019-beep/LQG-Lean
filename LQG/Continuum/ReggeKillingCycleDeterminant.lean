import Init.Grind
/-! All-period discriminant, in a splitting field represented here
by rational reciprocal roots. The analytic unitary continuation is in notes. -/
namespace LQG.Continuum.ReggeKillingCycleDeterminant
def tracePoly : Nat → Rat → Rat
| 0, _ => 2
| 1, x => 2*x
| n+2, x => 2*x*tracePoly (n+1) x-tracePoly n x
def power : Nat → Rat → Rat
| 0, _ => 1
| n+1, x => power n x*x
theorem reciprocal_trace (x z w : Rat) (a : z+w=2*x) (b : z*w=1) :
 (n : Nat) → tracePoly n x=power n z+power n w
| 0 => by unfold tracePoly power;grind
| 1 => by change 2*x=(1*z)+(1*w);grind
| n+2 => by
 have u:=reciprocal_trace x z w a b n
 have v:=reciprocal_trace x z w a b (n+1)
 rw [tracePoly,v,u]
 simp only [power]
 grind
theorem reciprocal_boundary (u v : Rat) (h : u*v=1) :
 (u-1)*(v-1) = 2-(u+v) := by grind
#print axioms reciprocal_trace
end LQG.Continuum.ReggeKillingCycleDeterminant
