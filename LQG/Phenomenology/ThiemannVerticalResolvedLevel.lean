import Std
namespace LQG.Phenomenology.ThiemannVerticalResolvedLevel
open Lean.Grind Std
def blas (u:Rat):Nat→Rat
| 0=>u^2
| 1=> -2*u*(1-u^2)
| k+2=>u^k*(1-u^2)*(((k:Rat)+1)-((k:Rat)+3)*u^2)
theorem first (u:Rat):blas u 1-2*u*blas u 0= -2*u ∧ blas u 2-2*u*blas u 1+u^2*blas u 0=1:=by simp [blas];grind
theorem all_fourier (u:Rat)(k:Nat):blas u (k+3)-2*u*blas u (k+2)+u^2*blas u (k+1)=0:=by
 cases k with
 | zero=>simp [blas];grind
 | succ k=>simp only [blas,Semiring.pow_succ,Semiring.natCast_succ];grind
def row (v j a b c n:Rat):Rat:=(n+j)*((n-j-2)-(n-j+2)*v)+a+b*n+c*n*(n-1)
theorem exact_infinite_tail (v j a b c n k:Rat):
 2*row v j a b c (n+2*k)=2*row v j a b c n+
 2*k*(row v j a b c (n+2)-row v j a b c n)+
 k*(k-1)*(row v j a b c (n+4)-2*row v j a b c (n+2)+row v j a b c n):=by unfold row;grind
def P (x:Rat):Rat:=7525+6900*x+3150*x^2+900*x^3+135*x^4
theorem decrement (x:Rat):81*(x+1)^4+(2/5)*P (x+1)=P x:=by unfold P;grind
def moment:Nat→Rat | 0=>0 | n+1=>moment n+(2/5:Rat)^n*((n:Rat)+1)^4
theorem all_moment_prefix (n:Nat):81*moment n+(2/5:Rat)^n*P n=7525:=by
 induction n with
 | zero=>decide +kernel
 | succ n ih=>
   simp only [moment,Semiring.pow_succ,Semiring.natCast_succ]
   have e:=decrement (n:Rat)
   calc _ = 81*moment n+(2/5:Rat)^n*(81*((n:Rat)+1)^4+(2/5)*P ((n:Rat)+1)):=by grind
        _ = _ :=by rw [e];exact ih
theorem trace_ratio (L γ r:Rat)(h:L^2-γ^2=1)(hr:r=L-γ):(1+r^2)*γ=(1-r^2)*L:=by
 calc _=(1-r^2)*L+(L-γ)*((L^2-γ^2)-1):=by rw [hr];grind
      _=_:=by rw [h];grind
theorem first_site_correction (g R:Rat)(h:8*(1+g)*(1+2*g)*R=1-2*g^2):
 (1+g)*(1+2*g)*(16*g*R+2*g-3)= -(5*g+3):=by grind
theorem temple (r v e:Rat)(h:0≤v+r^2-e*r):(-r)*r-v≤(-r)*e:=by grind
end LQG.Phenomenology.ThiemannVerticalResolvedLevel
#print axioms LQG.Phenomenology.ThiemannVerticalResolvedLevel.all_fourier
#print axioms LQG.Phenomenology.ThiemannVerticalResolvedLevel.exact_infinite_tail
#print axioms LQG.Phenomenology.ThiemannVerticalResolvedLevel.all_moment_prefix
#print axioms LQG.Phenomenology.ThiemannVerticalResolvedLevel.first_site_correction
