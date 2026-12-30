import LQG.Kinematics.PolymerUniformProbeAccuracy
/-! Actual momentum cost of the finite rectangular charge shadows.
Each phase ensemble has the same uniform diagonal on its occupied
grid. Integrate the charge tag exactly over that diagonal; this is not
an approximation to the entire scalar Fock phase-space state. -/
namespace LQG.Kinematics.Polymer.Window.Momentum
open Lean.Grind
variable {K:Type} [CommRing K]
abbrev nK (n:Nat):K:=Matter.Binary.countK K n
def integrate : Nat→(K→K)→K
 | 0,_=>0 | n+1,f=>integrate n f+f (nK n)
theorem cong (n:Nat) (f g:K→K) (e:∀x,f x=g x):integrate n f=integrate n g:=by
 rw [funext e]
theorem scal (n:Nat) (c:K) (f:K→K):integrate n (fun x=>c*f x)=c*integrate n f:=by
 induction n with
 | zero=>dsimp [integrate];grind
 | succ n ih=>dsimp [integrate];rw [ih];grind
theorem plus (n:Nat) (f g:K→K):integrate n (fun x=>f x+g x)=integrate n f+integrate n g:=by
 induction n with
 | zero=>dsimp [integrate];grind
 | succ n ih=>dsimp [integrate];rw [ih];grind
theorem const (n:Nat) (a:K):integrate n (fun _=>a)=nK n*a:=by
 induction n with
 | zero=>dsimp [integrate,nK,Matter.Binary.countK];grind
 | succ n ih=>dsimp [integrate];rw [ih];change _=(nK n+1)*a;grind

theorem odd_linear (n:Nat) (a b:K):integrate n (fun x=>a+b*(2*x+1))=
 nK n*a+nK n*nK n*b:=by
 induction n with
 | zero=>dsimp [integrate,nK,Matter.Binary.countK];grind
 | succ n ih=>dsimp [integrate];rw [ih];change _=(nK n+1)*a+(nK n+1)*(nK n+1)*b;grind
theorem odd_second (n:Nat) (a b:K):3*integrate n (fun x=>(a+b*(2*x+1))*(a+b*(2*x+1)))=
 3*nK n*a*a+6*nK n*nK n*a*b+nK n*(4*nK n*nK n-1)*b*b:=by
 induction n with
 | zero=>dsimp [integrate,nK,Matter.Binary.countK];grind
 | succ n ih=>
   simp only [integrate];change _=3*(nK n+1)*a*a+6*(nK n+1)*(nK n+1)*a*b+
     (nK n+1)*(4*(nK n+1)*(nK n+1)-1)*b*b
   grind
def centered (w:Nat)(a b x:K):K:=a-b*nK w+b*(2*x+1)
theorem one_mean (w:Nat)(a b:K):integrate w (centered w a b)=nK w*a:=by
 unfold centered;rw [odd_linear];grind
theorem one_second (w:Nat)(a b:K):3*integrate w (fun x=>centered w a b x*centered w a b x)=
 nK w*(3*a*a+(nK w*nK w-1)*b*b):=by
 unfold centered;rw [odd_second];grind
/-- Cartesian product of w choices 0..w−1 in each of the physically
independent charge directions. The output is twice the centered charge
plus the supplied offset. -/
def grid (w:Nat):List K→K→(K→K)→K
 | [],a,f=>f a
 | b::bs,a,f=>integrate w (fun x=>grid w bs (centered w a b x) f)
def mass (w:Nat):List K→K
 | []=>1 | _::bs=>nK w*mass w bs
def scale2 : List K→K
 | []=>0 | b::bs=>b*b+scale2 bs
theorem mean (w:Nat)(bs:List K)(a:K):
 grid w bs a (fun z=>z)=mass w bs*a:=by
 induction bs generalizing a with
 | nil=>dsimp [grid,mass];grind
 | cons b bs ih=>
   dsimp [grid,mass];simp only [ih];rw [scal,one_mean];grind
theorem second (w:Nat)(bs:List K)(a:K):
 3*grid w bs a (fun z=>z*z)=mass w bs*(3*a*a+(nK w*nK w-1)*scale2 bs):=by
 induction bs generalizing a with
 | nil=>dsimp [grid,mass,scale2];grind
 | cons b bs ih=>
   change 3*integrate w (fun x=>grid w bs (centered w a b x) (fun z=>z*z))=_
   rw [←scal];simp only [ih];rw [scal,plus]
   have q:integrate w (fun x=>3*centered w a b x*centered w a b x)=nK w*(3*a*a+(nK w*nK w-1)*b*b):=by
     rw [cong w _ (fun x=>3*(centered w a b x*centered w a b x)) (fun x=>by grind),scal,one_second]
   rw [q,const]
   dsimp [mass,scale2];grind
#print axioms mean
#print axioms second
end LQG.Kinematics.Polymer.Window.Momentum
