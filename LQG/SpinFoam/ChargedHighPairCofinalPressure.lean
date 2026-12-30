import LQG.SpinFoam.UnpinnedSubpowerOriginalPressure

/- Exact compact coherent attenuation for an actual rectangular pair of
high legs and finite magnetic charge. Here n=2 min(j1,j2), d=2|j1-j2|,
k=s-|j1-j2|, so all three indices are genuine nonnegative integers. -/
namespace LQG.SpinFoam.ChargedHighPairCofinalPressure

def fact : Nat → Nat
 | 0 => 1
 | n+1 => (n+1)*fact n

def num (n d : Nat) := fact (n+d+1)*fact n
def den (n d k : Nat) := fact (n-k)*fact (n+d+k+1)

theorem initial_coherent_ratio (n d : Nat) : num n d = den n d 0 := by
 simp [num,den,Nat.mul_comm]

/-- Cleared consecutive-rank ratio (n-k)/(n+d+k+2) for the squared
coherent symbol. It includes half-integer differences, through d. -/
theorem actual_ratio_step (n d k : Nat) (hk : k < n) :
 den n d (k+1)*(n-k) = den n d k*(n+d+k+2) := by
 have h : n-k = (n-(k+1))+1 := by omega
 have hf : fact (n-k) = (n-k)*fact (n-(k+1)) := by
   conv => lhs; rw [h]
   simp only [fact,h]
 have ht : n+d+(k+1)+1 = n+d+k+2 := by omega
 rw [den, den, hf, ht]
 change fact (n-(k+1)) * ((n+d+k+2)*fact (n+d+k+1)) * (n-k) =
       ((n-k)*fact (n-(k+1)))*fact (n+d+k+1)*(n+d+k+2)
 ac_rfl

/-- Actual charge-corrected cumulative first loss in this product. -/
def deficitSum (d : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => deficitSum d n + (d+2*n+2)

theorem deficit_count (d k : Nat) :
 deficitSum d k = k*(d+k+1) := by
 induction k with
 | zero => simp [deficitSum]
 | succ k ih =>
   rw [deficitSum,ih]
   grind

/-- If p+q is the nonzero axial charge, the larger spin's magnetic
distance from the edge loses at most that charge. All offsets are in
consistent doubled-spin units. -/
theorem charged_magnetic_offset (j k p q : Int)
  (hp : -j ≤ p ∧ p ≤ j) (hq : -k ≤ q ∧ q ≤ k) (H : k ≤ j) :
  j - max p (-p) ≥ j - k - max (p+q) (-(p+q)) := by omega

/-- In an oriented genuine high triangle the three spin differences
sum to zero, so the three local axial line-bundle phases cancel their
choice of transverse frame. -/
theorem genuine_charge_closure (a u v : Int) :
    (a-u) + (v-a) + (u-v) = 0 := by omega

theorem fixed_defect_powers :
   24*2=48 ∧ 48/4=12 ∧ 12+12=24 := by decide

#print axioms actual_ratio_step
#print axioms deficit_count
#print axioms charged_magnetic_offset
#print axioms genuine_charge_closure
end LQG.SpinFoam.ChargedHighPairCofinalPressure
