import Std
namespace LQG.Geometry.PortShapeTransfer
open Lean.Grind
variable {R I U:Type} [CommRing R]
def sm (xs:List I) (f:I→R):R := xs.foldr (fun i t=>f i+t) 0
theorem scale (xs:List I) (a:R) (f:I→R) : sm xs (fun i=>a*f i)=a*sm xs f := by
 induction xs with
 | nil => simp [sm] <;> grind
 | cons h t ih =>
   change a*f h+sm t (fun i=>a*f i)=a*(f h+sm t f)
   rw [ih];grind
theorem row (bs:List I) (ys:I→List U) (q qb:I→U→R) (h:I→R) (t:I→I→R) (n:R)
 (hn:∀b,sm (ys b) (fun y=>q b y*qb b y)=n) (a:I) (x:U) (hz:sm bs (fun b=>t a b*h b)=0) :
 sm bs (fun b=>sm (ys b) (fun y=>q a x*t a b*q b y*(h b*qb b y)))=0 := by
 have f:(fun b=>sm (ys b) (fun y=>q a x*t a b*q b y*(h b*qb b y)))=(fun b=>(q a x*n)*(t a b*h b)):=funext fun b=>by
   rw [show (fun y=>q a x*t a b*q b y*(h b*qb b y))=(fun y=>(q a x*t a b*h b)*(q b y*qb b y)) from funext fun y=>by grind,scale,hn b];grind
 rw [f,scale,hz];grind
def sumN (f:Nat→R):Nat→R | 0=>0 | n+1=>sumN f n+f n
theorem phase_error (p c:Nat→R) (n:Nat):
 p 0+p n+sumN (fun i=>p i+p (i+1)-2*c i) n=2*(sumN p n+p n)-2*sumN c n:=by
 induction n with
 | zero=>simp [sumN] <;> grind
 | succ n ih=>simp only [sumN];grind
theorem three_bins (w t x y:R)(h:w^2=3):
 let a:=t+2*x;let b:=t-x+w*y;let c:=t-x-w*y;
 a^2+b^2+c^2-a*b-b*c-c*a=9*(x^2+y^2):=by dsimp;have m:=congrArg (fun a:R=>a*y^2) h;grind
#print axioms row
#print axioms phase_error
end LQG.Geometry.PortShapeTransfer
