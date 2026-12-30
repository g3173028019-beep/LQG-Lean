import Init.Grind

namespace LQG.Continuum.EPRLRingChainTransfer

/-! Banded propagation and finite geometric series used for the actual
open EPRL ring chain. The finite proof of the physical Schur block and
whitening norm is in the independent interval replay. -/

def walk (a b : Nat → Rat) : Nat → Nat → Nat → Rat
| 0,i,j => if i=j then 1 else 0
| n+1,i,j => (if i=0 then 0 else a i*walk a b n (i-1) j) + b i*walk a b n (i+1) j

theorem nearestSupport (a b : Nat → Rat) (n : Nat) :
 ∀i j,i+n<j → walk a b n i j=0 := by
 induction n with
 | zero =>
   intro i j h
   simp [walk,show i≠j by omega]
 | succ n ih =>
   intro i j h
   have u:=ih (i-1) j (by omega)
   have v:=ih (i+1) j (by omega)
   simp [walk,u,v] <;> decide +kernel

def pwr (r : Rat) : Nat → Rat
| 0 => 1
| n+1 => pwr r n*r

def geo (r : Rat) : Nat → Rat
| 0 => 0
| n+1 => geo r n + pwr r n

theorem geometric (r : Rat) (n : Nat) : (1-r)*geo r n=1-pwr r n := by
 induction n with
 | zero => simp [geo,pwr] <;> decide +kernel
 | succ n ih => simp only [geo,pwr]; grind

def step : Rat := 409/500
theorem trueBlockBounds :
 2*(409/1000:Rat)=step ∧ 0<step ∧ step<1 ∧
 (1/10000:Rat)/(1-step)=1/1820 ∧ step^39/1820<1/4000000 := by decide +kernel

theorem variableCount (N : Nat) (nonempty : 1≤N) :
  197*N+5*(N-1)=202*N-5 := by omega

end LQG.Continuum.EPRLRingChainTransfer
