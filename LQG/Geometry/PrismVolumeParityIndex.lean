import Std
namespace LQG.Geometry.PrismVolumeParityIndex
/-- Alternating sum of n consecutive terms of the arithmetic progression b,b+s,.... -/
def alt : Nat → Int → Int → Int
  | 0, _, _ => 0
  | 1, b, _ => b
  | n+2, b, s => -s + alt n (b+2*s) s
theorem even (k:Nat) (b s:Int) : alt (2*k) b s= -(k:Int)*s := by
  induction k generalizing b with
  | zero => simp [alt]
  | succ k ih =>
    rw [Nat.mul_succ]
    have hcast : ((k+1:Nat):Int)=(k:Int)+1 := by omega
    simp only [alt,ih] <;> grind
theorem odd (k:Nat) (b s:Int) : alt (2*k+1) b s=b+(k:Int)*s := by
  induction k generalizing b with
  | zero => simp [alt]
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 from by omega]
    have hcast : ((k+1:Nat):Int)=(k:Int)+1 := by omega
    simp only [alt,ih] <;> grind
/-- Opposite-cap exchange on five equal integer spins: the two segments of the true Clebsch multiplicity. -/
def cap (j:Nat):Int:=alt (j+1) 1 2 + alt j ((j:Int)+1) 1
theorem cap_index (k:Nat) : cap (2*k)=(k:Int)+1 ∧ cap (2*k+1)=(k:Int) := by
  constructor
  · dsimp [cap]; rw [odd,even]; omega
  · dsimp [cap]; rw [show 2*k+1+1=2*(k+1) from by omega,even,odd]; omega
theorem parity_lower_arithmetic (a b d c p:Int) (h:3*a=2*c+p) (i:3*b=p-c) (j:3*d=c-p) :
  3*(a-b+2*d)=5*c-2*p := by omega
#print axioms cap_index
end LQG.Geometry.PrismVolumeParityIndex
