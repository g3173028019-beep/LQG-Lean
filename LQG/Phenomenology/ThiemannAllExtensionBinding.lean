import Std
namespace LQG.Phenomenology.ThiemannAllExtensionBinding
open Std Lean.Grind
def plus (m p : Rat) := p-m
def minus (m x p : Rat) := p-2*x+m
theorem source_row (g m x p : Rat) :
    (plus m p)^2-g*(minus m x p)^2 =
    (1-g)*(m^2+p^2)-2*(1+g)*m*p+4*g*x*(m+p)-4*g*x^2 := by
  unfold plus minus;grind

theorem hardy_source (a l g u x : Rat) :
    (l-g)*x^2-a^2*l*u^2 =
    (l-g)*(x+a*u)^2+a*(2-a)*g*u^2
      -2*a*(a*l+(1-a)*g)*u^2-2*a*(l-g)*u*x := by grind

theorem low_jet (a n : Rat) :
    (2*n+1)*(2*a+2*n)-a*(1-a)=(2*n+a)*(2*n+a+1) := by grind

theorem volterra_step (a v j left : Rat) (h:left= -v+2*a*j) :
    (1-a)*left-(1+a)*v= -2*v+2*a*(1-a)*j := by rw [h];grind

theorem raw_bump_norm (r : Rat) :
    (1-r)^2*(1+r)^2+(1-r)^2*(2-r^2)=(1-r)^2*(3+2*r) := by grind

def higher (a x : Rat) : Nat → Rat
| 0 => 0
| j+1 => higher a x j+(a+2*((j:Rat)+1))*x^(j+1)
theorem tower_all_prefix (a x : Rat) (j : Nat) :
    (1-x)^2*higher a x j =
    x*(a*(1-x)+2)-x^(j+1)*((a+2*((j:Rat)+1))*(1-x)+2*x) := by
  induction j with
  | zero => simp [higher];grind
  | succ j ih =>
    simp only [higher,Semiring.natCast_succ,Semiring.pow_succ] at *
    calc
      _ = (1-x)^2*higher a x j+
               (1-x)^2*((a+2*((j:Rat)+1))*(x^j*x)) := by grind
      _ = _ := by grind
end LQG.Phenomenology.ThiemannAllExtensionBinding
#print axioms LQG.Phenomenology.ThiemannAllExtensionBinding.hardy_source
#print axioms LQG.Phenomenology.ThiemannAllExtensionBinding.volterra_step
#print axioms LQG.Phenomenology.ThiemannAllExtensionBinding.tower_all_prefix
