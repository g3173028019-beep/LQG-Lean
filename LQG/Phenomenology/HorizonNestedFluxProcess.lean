import Std
/-! Exact step law of the squared resultant in an arbitrary-colour
untruncated physical word. Genuine all-admissible-colour sums, not a
postulated diffusion: row mass, drift and bracket come from the same
integer triangle ladder. -/
namespace LQG.Phenomenology.HorizonNestedFluxProcess
open Std Lean.Grind

/-- n consecutive step-two magnetic dimensions x+1,x+3,...,x+2n−1. -/
def row (f:Int→Int) (x:Int) : Nat → Int
  | 0 => 0
  | n+1 => row f x n+f (x+2*(n:Int)+1)
theorem telescope (f F:Int→Int) (C x:Int) (n:Nat)
    (step:∀m:Int, F (m+2)-F m=C*f (m+1)) :
    C*row f x n=F (x+2*(n:Int))-F x := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    have hs:=step (x+2*(n:Int))
    have hc : ((n+1:Nat):Int)=(n:Int)+1 := by omega
    have he : x+2*((n:Int)+1)=(x+2*(n:Int))+2 := by grind
    rw [row,hc,he];grind

def m0 (x:Int) :Int:=x
def m1 (x:Int) :Int:=x*(x^2-1)
def m2 (x:Int) :Int:=x*(x^2-1)^2
def F0 (x:Int) :Int:=x^2
def F1 (x:Int) :Int:=x^4-4*x^2
def F2 (x:Int) :Int:=x^2*(x^2-4)^2
theorem primitive0 (x:Int): F0 (x+2)-F0 x=4*m0 (x+1):=by dsimp [F0,m0];grind
theorem primitive1 (x:Int): F1 (x+2)-F1 x=8*m1 (x+1):=by dsimp [F1,m1];grind
theorem primitive2 (x:Int): F2 (x+2)-F2 x=12*m2 (x+1):=by dsimp [F2,m2];grind

/-- In physical use A=max(a,b)+1 and n=min(a,b)+1; each integer row
index is c+1 on the true triangle and no accidental magnetic index. -/
theorem mass (A:Int) (n:Nat) :
    4*row m0 (A-(n:Int)) n=4*A*(n:Int) := by
  rw [telescope m0 F0 4 _ _ primitive0];dsimp [F0];grind
theorem drift (A:Int) (n:Nat) :
    8*row m1 (A-(n:Int)) n=8*A*(n:Int)*(A^2+(n:Int)^2-2) := by
  rw [telescope m1 F1 8 _ _ primitive1];dsimp [F1];grind
theorem second (A:Int) (n:Nat) :
    12*row m2 (A-(n:Int)) n =
      4*A*(n:Int)*(3*(A^2+(n:Int)^2-2)^2+4*(A^2-1)*((n:Int)^2-1)) := by
  rw [telescope m2 F2 12 _ _ primitive2];dsimp [F2];grind
end LQG.Phenomenology.HorizonNestedFluxProcess
#print axioms LQG.Phenomenology.HorizonNestedFluxProcess.second
