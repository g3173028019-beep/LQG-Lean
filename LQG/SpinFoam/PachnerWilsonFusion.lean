import Std
namespace LQG.SpinFoam.PachnerWilsonFusion
/-- Doubled spin labels; one entry per coupling channel. -/
def fusion : Nat→Nat→List Nat
  | 0,b => [b]
  | a+1,0 => [a+1]
  | a+1,b+1 => (a+b+2)::fusion a b

theorem member (a b k : Nat) : k∈fusion a b ↔ a≤b+k ∧ b≤a+k ∧ k≤a+b ∧ (a+b+k)%2=0 := by
  induction a generalizing b with
  | zero => simp [fusion] <;> omega
  | succ a ih => cases b with
    | zero => simp [fusion] <;> omega
    | succ b => simp only [fusion,List.mem_cons,ih];omega

def dimSum : List Nat→Nat
  | []=>0
  | x::xs=>x+1+dimSum xs

theorem fusionDegree (a b : Nat) : dimSum (fusion a b)=(a+1)*(b+1) := by
  induction a generalizing b with
  | zero => simp [fusion,dimSum]
  | succ a ih => cases b with
    | zero => simp [fusion,dimSum]
    | succ b => simp only [fusion,dimSum,ih];simp [Nat.add_mul,Nat.mul_add,Nat.succ_eq_add_one] <;> omega
private theorem da (xs ys : List Nat) : dimSum (xs++ys)=dimSum xs+dimSum ys := by
  induction xs with
  | nil => simp [dimSum]
  | cons x xs h => simp [dimSum,h,Nat.add_assoc]
private theorem fd (j : Nat) (xs : List Nat) : dimSum (xs.flatMap (fusion j))=(j+1)*dimSum xs := by
  induction xs with
  | nil => simp [dimSum]
  | cons x xs ih =>
    change dimSum (fusion j x++ xs.flatMap (fusion j))=(j+1)*(x+1+dimSum xs)
    rw [da,fusionDegree,ih,Nat.mul_add]
    simp [Nat.mul_add]

def tripleChannels (j b s : Nat) := (fusion b s).flatMap (fusion j)
/-- Sum over k with its actual intertwiner multiplicity, used in the physical transfer bound and independent BF check. -/
theorem thetaEndpointTrace (j b s : Nat) : dimSum (tripleChannels j b s)=(j+1)*(b+1)*(s+1) := by
  simp [tripleChannels,fd,fusionDegree,Nat.mul_assoc]
#print axioms thetaEndpointTrace
end LQG.SpinFoam.PachnerWilsonFusion
