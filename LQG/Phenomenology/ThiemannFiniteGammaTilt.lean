import Std
namespace LQG.Phenomenology.ThiemannFiniteGammaTilt
open Std Lean.Grind
theorem remove_volterra (d h y yp ypp : Rat) :
  -(1+h)*(ypp+d*yp)+(d*(1+h)-1)*(yp+d*y)+d*(1-d)*y =
     -(1+h)*ypp-yp+d^2*h*y := by grind

theorem compact_source (d h t y yp ypp : Rat) (ht:(1+h)*t^2=h) :
  -(1+h)*(t^2*ypp+t*(1-t^2)*yp)+t*yp+d^2*h*y =
    -h*(ypp-d^2*y) := by
  have h1 : (1+h)*(1-t^2)=1 := by grind
  calc
    _ = -((1+h)*t^2)*ypp-t*((1+h)*(1-t^2))*yp+t*yp+d^2*h*y := by grind
    _ = _ := by rw [ht,h1];grind

def bulk (u : Rat) : Nat → Rat
| 0 => 0
| n+1 => bulk u n+((n:Rat)-u)^2
theorem all_bulk (u : Rat) (n : Nat) :
    6*bulk u n=(n:Rat)*((n:Rat)-1)*(2*(n:Rat)-1)-
    6*(n:Rat)*((n:Rat)-1)*u+6*(n:Rat)*u^2 := by
  induction n with
  | zero => simp [bulk] <;> grind
  | succ n ih =>
    simp only [bulk,Semiring.natCast_succ]
    calc
      _ = 6*bulk u n+6*((n:Rat)-u)^2 := by grind
      _ = _ := by rw [ih];grind

theorem two_resistances (u : Rat) (n : Nat) :
    24*(bulk u n+(n:Rat)*u^2)=48*(n:Rat)*(u-((n:Rat)-1)/4)^2+
    (n:Rat)*((n:Rat)-1)*(5*(n:Rat)-1) := by
  have H:=all_bulk u n
  calc
    _ = 4*(6*bulk u n)+24*(n:Rat)*u^2 := by grind
    _ = _ := by rw [H];grind

theorem mirror_leading (d : Rat) :
  -d*(d-1)*(d-1)-2*d*(d-1)=d*(1-d)*(d+1) := by grind
end LQG.Phenomenology.ThiemannFiniteGammaTilt
#print axioms LQG.Phenomenology.ThiemannFiniteGammaTilt.compact_source
#print axioms LQG.Phenomenology.ThiemannFiniteGammaTilt.two_resistances
