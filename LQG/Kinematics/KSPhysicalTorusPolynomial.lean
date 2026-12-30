import LQG.Kinematics.KSTorusScreeningPolynomial
/-! Recover the actual gauge-angle polynomial from its Fourier
coefficients by finite Horner evaluation. No assumption connecting
the two endpoint coefficients to the true physical test is needed. -/
namespace LQG.Kinematics.KS.OneRank.Torus
open Lean.Grind
variable {R:Type}[CommRing R]
private theorem assoc (a b c:C R):mul a (mul b c)=mul (mul a b) c:=by apply Prod.ext <;> dsimp [mul] <;> grind
private theorem middle (z a b c d:C R):plus (plus a b) (mul z (plus c d))=plus (plus a (mul z c)) (plus b (mul z d)):=by
 apply Prod.ext <;> dsimp [mul,plus] <;> grind
def eval (z:C R):Nat→(Nat→C R)→C R
 | 0,_=>zero | n+1,c=>plus (c 0) (mul z (eval z n (fun k=>c (k+1))))
theorem eval_sum (z:C R)(n:Nat)(c d:Nat→C R):
 eval z n (fun k=>plus (c k) (d k))=plus (eval z n c) (eval z n d):=by
 induction n generalizing c d with
 | zero=>apply Prod.ext <;> dsimp [eval,zero,plus] <;> grind
 | succ n ih=>simp only [eval];rw [ih];exact middle .. 
theorem eval_multiple (z r:C R)(n:Nat)(c:Nat→C R):
 eval z n (fun k=>mul r (c k))=mul r (eval z n c):=by
 induction n generalizing c with
 | zero=>apply Prod.ext <;> dsimp [eval,zero,mul] <;> grind
 | succ n ih=>
  dsimp only [eval];rw [ih]
  apply Prod.ext <;> dsimp [plus,mul] <;> grind
def delay (c:Nat→C R):Nat→C R | 0=>zero | k+1=>c k
theorem eval_delay (z:C R)(n:Nat)(c:Nat→C R):eval z (n+1) (delay c)=mul z (eval z n c):=by
 dsimp only [eval,delay];apply Prod.ext <;> dsimp [zero,plus] <;> grind
theorem extend (z:C R)(n:Nat)(c:Nat→C R)(h:c n=zero):eval z (n+1) c=eval z n c:=by
 induction n generalizing c with
 | zero=>dsimp only [eval];rw [h];apply Prod.ext <;> dsimp [mul,plus,zero] <;> grind
 | succ n ih=>exact congrArg (fun t=>plus (c 0) (mul z t)) (ih (fun k=>c (k+1)) h)
def monic (z:C R):List (C R)→C R | []=>one | a::as=>mul (plus z (neg a)) (monic z as)
theorem coords (z:C R)(xs:List (C R)):eval z (xs.length+1) (coefficients xs)=monic z xs:=by
 induction xs with
 | nil=>apply Prod.ext <;> dsimp [one,zero,eval,monic,plus,mul,coefficients] <;> grind
 | cons a xs ih=>
  have split:coefficients (a::xs)=(fun k=>plus (delay (coefficients xs) k) (mul (neg a) (coefficients xs k))):=by
   funext k;cases k with | zero=>apply Prod.ext <;> dsimp [coefficients,delay,plus,zero] <;> grind | succ k=>rfl
  change eval z ((xs.length+1)+1) _=mul (plus z (neg a)) (monic z xs)
  rw [split,eval_sum,eval_delay,eval_multiple,extend z (xs.length+1) (coefficients xs) (past _ (by omega)),ih]
  apply Prod.ext <;> dsimp [mul,plus] <;> grind
theorem measured (z:C R)(xs:List (C R)):
 eval z (xs.length+3) (shifted xs)=mul (plus (mul z z) one) (monic z xs):=by
 have split:shifted xs=fun k=>plus (coefficients xs k) (delay (delay (coefficients xs)) k):=by
  funext k;cases k with
  | zero=>apply Prod.ext <;> dsimp [shifted,delay,plus,zero] <;> grind
  | succ k=>cases k with
            | zero=>apply Prod.ext <;> dsimp [shifted,delay,plus,zero] <;> grind
            | succ k=>rfl
 rw [split,eval_sum,eval_delay,eval_delay,extend z (xs.length+2) (coefficients xs) (past _ (by omega)),
  extend z (xs.length+1) (coefficients xs) (past _ (by omega)),coords]
 apply Prod.ext <;> dsimp [plus,mul,one] <;> grind
#print axioms coords
#print axioms measured
end LQG.Kinematics.KS.OneRank.Torus
