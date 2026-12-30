import Std
namespace LQG.Phenomenology.ThiemannSmallGammaMirror
open Std Lean.Grind

theorem small_signed_wall (d : Rat) :
    (4-2*d)*(2*(1-d))-(4*(1-d)^2-d^2)=(2-d)^2 := by grind

theorem mirrored_source (d s y v a : Rat) :
    -(1+s)*a-v+d^2*s*y =
      -(1+s)*(a+d*v)-(1-d)*v+d*s*(v+d*y) := by grind

theorem twice_cross_boundary (d y v a : Rat) :
    (a+v)*(a-d^2*y)-(a+d*v)^2 =
      (1-2*d)*v*a-d^2*(v^2+y*a)-d^2*y*v := by grind

theorem gauss_coefficient (n a : Rat) :
    (a+2*n)*(n-1+a)*(n-a)-(2*a+2*n-2)*n^2 =
      -a*(a+n)*(a+n-1) := by grind

def pol (A : Nat → Rat) (m : Rat) : Nat → Rat
| 0 => A 0
| n+1 => pol A m n+A (n+1)*m^(n+1)
def derivTimes (A : Nat → Rat) (m : Rat) : Nat → Rat
| 0 => 0
| n+1 => derivTimes A m n+((n:Rat)+1)*A (n+1)*m^(n+1)
def correction (B : Nat → Rat) (m : Rat) : Nat → Rat
| 0 => 0
| n+1 => correction B m n+B (n+1)*m^(n+1)

theorem all_secular_partials (A B : Nat → Rat) (a m : Rat)
    (ha : A 0=1) (hs : ∀ j : Nat,
      (a+2*((j:Rat)+1))*A (j+1)-(2*a+2*(j:Rat))*A j = -a*B (j+1))
    (n : Nat) :
    (a-2*a*m)*pol A m n+2*(1-m)*derivTimes A m n =
      a-a*correction B m n-(2*a+2*(n:Rat))*A n*m^(n+1) := by
  induction n with
  | zero => simp [pol, derivTimes, correction, ha] <;> grind
  | succ n ih =>
    have ht := congrArg (fun x : Rat => x*m^(n+1)) (hs n)
    simp only [pol, derivTimes, correction, Semiring.natCast_succ]
    calc
      _ = (a-2*a*m)*pol A m n+2*(1-m)*derivTimes A m n+
        ((a+2*((n:Rat)+1))-(2*a+2*((n:Rat)+1))*m)*A (n+1)*m^(n+1) := by grind
      _ = _ := by rw [ih]; simp only [Semiring.pow_succ] at *; grind

theorem beta_A_mirror (d : Rat) :
  (-(2*d+d^3))+2*d*(1+2*d^2)-3*d^3=0 := by grind
theorem beta_B_mirror (e : Rat) :
  -(2*e+e^3)+2*e*(1+2*e^2)+3*(2*(1-e)-e^2)*e-
      6*e*(1-e)=0 := by grind
theorem odd_high_split (d : Rat) :
  4*d*(1-d)*((1-d)/4+2*(d-2)/15+
      d*(2-d)*((1-d)/4+(d/2-1)/5))+
      2*d^3*(1-d)*(2-d)/3 = -d*(1-d^4)/15 := by grind

end LQG.Phenomenology.ThiemannSmallGammaMirror
#print axioms LQG.Phenomenology.ThiemannSmallGammaMirror.all_secular_partials
