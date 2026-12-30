import Std
namespace LQG.Canonical.BianchiBFirstSlice
open Lean.Grind Std
variable {R:Type} [Field R]
def U6 (f:Int→Int→Int→Int→R) (i j k l:Int):R :=
 f (i+1) j k l+f i (j+1) k l+f i j (k+1) l+f i j k (l+1)+f (i+1) j k (l+1)+f i (j+1) (k+1) l
theorem multiplier (f:Int→Int→Int→Int→R) (u s v t:R)
 (h1:∀i j k l,f (i+1) j k l=u*f i j k l)
 (h2:∀i j k l,f i (j+1) k l=s*f i j k l)
 (h3:∀i j k l,f i j (k+1) l=v*f i j k l)
 (h4:∀i j k l,f i j k (l+1)=t*f i j k l)
 (i j k l:Int):U6 f i j k l=(u+s+v+t+u*t+v*s)*f i j k l := by
 simp only [U6,h1,h2,h3,h4]; grind
abbrev E := Int×Int
def add (x y:E):E := (x.1+y.1,x.2+y.2)
def mul (x y:E):E := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1-x.2*y.2)
def conj (x:E):E := (x.1-x.2,-x.2)
def sum6 (a b c d e f:E):E := add (add (add a b) (add c d)) (add e f)
def P (u s v t:E):E := sum6 u s v t (mul u t) (mul v s)
def Q (s t:E):E := sum6 s (conj s) t (conj t) (mul s (conj t)) (mul t (conj s))
def one:E := (1,0)
def w:E := (0,1)
def wb:E := (-1,-1)
def deriv (u t:E):E := mul u (add one t)
def det (a b:E):Int := a.1*b.2-a.2*b.1
theorem transverseZero : P w one wb one=(0,0) ∧ Q one one=(6,0) ∧ det (deriv w one) (deriv wb one)=4 := by decide +kernel
theorem thirdRoots : mul w w=wb ∧ mul w wb=one ∧ add one one≠(0,0) ∧ add one w≠(0,0) ∧ add one wb≠(0,0) := by decide +kernel
def pair (inv B D:Nat→R) : Nat→R×R
 | 0 => (0,1)
 | n+1 => let p:=pair inv B D n; (p.2,-inv n*(B n*p.2+D n*p.1))
theorem dualStep (A inv B D:Nat→R) (h:∀n,A n*inv n=1) (n:Nat) :
 A n*(pair inv B D (n+1)).2+B n*(pair inv B D n).2+D n*(pair inv B D n).1=0 := by
 rw [pair]
 have z:=congrArg (fun x:R=>x*(B n*(pair inv B D n).2+D n*(pair inv B D n).1)) (h n)
 grind
#print axioms multiplier
#print axioms transverseZero
#print axioms dualStep
end LQG.Canonical.BianchiBFirstSlice
