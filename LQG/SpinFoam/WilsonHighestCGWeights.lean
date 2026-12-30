import Std
namespace LQG.SpinFoam.WilsonHighestCGWeights

def pref (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => pref f n + f (n+1)
/-- Pascal rising-binomial row, B(a,k)=(a+k choose k). -/
def row : Nat → Nat → Nat
  | 0 => fun _ => 1
  | a+1 => pref (row a)

def conv : Nat → (Nat → Nat) → (Nat → Nat) → Nat
  | 0,f,g => f 0 * g 0
  | n+1,f,g => f 0 * g (n+1) + conv n (fun i => f (i+1)) g
private def ds (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => f i
private theorem rz (a : Nat) : row a 0=1 := by
  induction a with
  | zero => rfl
  | succ a h => exact h
private theorem rr (a : Nat) : row (a+1) = fun i => row a i + ds (row (a+1)) i := by
  funext i
  cases i with
  | zero => simp [row,pref,ds]
  | succ i => change pref (row a) i + row a (i+1) = row a (i+1) + pref (row a) i; omega
private theorem addC (n : Nat) (f h g : Nat → Nat) :
    conv n (fun i => f i + h i) g = conv n f g + conv n h g := by
  induction n generalizing f h with
  | zero => simp [conv,Nat.add_mul]
  | succ n ih =>
    simp only [conv,Nat.add_mul]
    rw [ih (fun i => f (i+1)) (fun i => h (i+1))]
    omega
private theorem dropC (n : Nat) (f g : Nat → Nat) : conv (n+1) (ds f) g = conv n f g := by
  simp [conv,ds]
private theorem splitC (a n : Nat) (g : Nat → Nat) :
    conv (n+1) (row (a+1)) g = conv (n+1) (row a) g + conv n (row (a+1)) g := by
  calc
    _ = conv (n+1) (fun i => row a i + ds (row (a+1)) i) g := congrArg (fun f => conv (n+1) f g) (rr a)
    _ = _ := by rw [addC,dropC]
private theorem onesC (g : Nat → Nat) (n : Nat) : conv n (fun _ => 1) g = pref g n := by
  induction n with
  | zero => simp [conv,pref]
  | succ n h => simp [conv,pref,h,Nat.add_comm]
/-- Exact normalization of the highest-weight Clebsch–Gordan packet at every finite offset q. -/
theorem risingVandermonde (a b n : Nat) : conv n (row a) (row b) = row (b+1+a) n := by
  induction a generalizing n with
  | zero => simpa [row] using onesC (row b) n
  | succ a ha =>
    induction n with
    | zero => simp [conv,rz]
    | succ n hn =>
      rw [splitC,ha,hn]
      change row (b+1+a) (n+1) + pref (row (b+1+a)) n = pref (row (b+1+a)) n + row (b+1+a) (n+1)
      omega
#print axioms risingVandermonde
end LQG.SpinFoam.WilsonHighestCGWeights
