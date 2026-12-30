import Std
namespace LQG.Geometry.WilsonSpinResolution
open Lean.Grind
variable {R:Type} [CommRing R]
attribute [local instance] Semiring.natCast
def sm : Nat→(Nat→R)→R | 0,_=>0 | n+1,f=>sm n f+f n
theorem spectral_row (n l:R):(n+1)*(n+2)-(n-l+1)*(n+l+2)=l*(l+1):=by grind
theorem sbp (n:Nat) (t:Nat→R) (c:R):sm n (fun j=>((j:R)+1-c)*(t j-t (j+1)))=sm n t-c*t 0-((n:R)-c)*t n:=by
 induction n with
 | zero=>simp only [sm,Semiring.natCast_zero];grind
 | succ n ih=>simp only [sm,Semiring.natCast_succ,ih];grind
theorem chain_edge (a b x y:R):a*b*(x-y)^2=a*b*x^2+a*b*y^2-2*(a*x)*(b*y):=by grind
theorem chain_ibp (n:Nat)(s y:Nat→R):sm n (fun j=>s j*s (j+1)*(y j-y (j+1))^2)=sm n (fun j=>s j*s (j+1)*(y j)^2+s j*s (j+1)*(y (j+1))^2-2*(s j*y j)*(s (j+1)*y (j+1))):=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [sm,ih,chain_edge]
#print axioms spectral_row
#print axioms sbp
#print axioms chain_ibp
end LQG.Geometry.WilsonSpinResolution
