import Std
namespace LQG.Phenomenology.ThiemannExtensionCriticalBinding
open Lean.Grind Std
theorem diameter (a b y r:Rat):(-b*y^2-a*r-b*r^2)*a+(a*y)*(2*b*y)= -a^2*r+a*b*(y^2-r^2):=by grind
theorem gram (b:Rat):9*((2*b^2)*(4*(1-b^2)^2)-(8*b*(1-b^2)/3)^2)=8*b^2*(1-b^2)^2:=by grind
theorem true_first_jets (b:Rat):
 (4*(b+1)*(b-1)*b^3/3)*(2*b^2)=(-b^4)*(-8*(b+1)*(b-1)*b/3) ∧
 720*((-2*b^2*(b-2)*(b+2)*(13*b^2+2)/45)*(2*b^2)-(-b^4)*(2*b^4-4*b^2+1))=4*(2*b^2)^2*(38*b^4+20*b^2+77) ∧
 (38*b^4+20*b^2+77)/720-(1-b^2)^2/144=(11*b^4+10*b^2+24)/240:=by grind
theorem tilt_rows (n:Rat):2*((2*n+1)^2-(2*n-1)^2)=16*n ∧ (2*n+1)+(2*n-1)=4*n ∧ (2*n-1)*(2*n+1)=4*n^2-1:=by grind
variable {R:Type} [CommRing R]
def cum (s:Nat→R):Nat→R | 0=>s 0 | j+1=>cum s j+s (j+1)
def work (s f:Nat→R):Nat→R | 0=>s 0*f 0 | j+1=>work s f j+s (j+1)*f (j+1)
def flux (s f:Nat→R):Nat→R | 0=>cum s 0*(f 0-f 1) | j+1=>flux s f j+cum s (j+1)*(f (j+1)-f (j+2))
theorem all_edges (s f:Nat→R)(n:Nat): work s f n=flux s f n+cum s n*f (n+1):=by
 induction n with
 | zero=>simp only [work,flux,cum];grind
 | succ n ih=>simp only [work,flux,cum,ih];grind
theorem grounded_energy (a r c m v:R):
 (a+r)*(v-2*c*m+(a+r)*c^2)=(a+r)*v-m^2+((a+r)*c-m)^2:=by grind
theorem original_chain_rates :
 (2/3-(2:Rat)^2/8)=1/6 ∧ ((2/3:Rat)/8)=1/12 ∧ ((1/6:Rat)/8)=1/48 ∧
 (1/12+1/48:Rat)=5/48 ∧ (5/48:Rat)*(768/5)=16:=by decide +kernel
end LQG.Phenomenology.ThiemannExtensionCriticalBinding
#print axioms LQG.Phenomenology.ThiemannExtensionCriticalBinding.diameter
#print axioms LQG.Phenomenology.ThiemannExtensionCriticalBinding.true_first_jets
#print axioms LQG.Phenomenology.ThiemannExtensionCriticalBinding.all_edges
#print axioms LQG.Phenomenology.ThiemannExtensionCriticalBinding.original_chain_rates
