import Std
namespace LQG.SpinFoam.HierarchicalMagneticWindow
/-- Signed twice-magnetic component in the doubled-spin n representation. -/
def comp (n k : Nat) : Int := 2*(k:Int)-(n:Int)
/-- A finite external leg allows a whole window, rather than exact zero. Under true triangle margins one of the actual diagonal Cartan factors must be far from both poles. -/
theorem interior_slot (a b c k l m t ext : Nat) (hk : k≤a) (hl : l≤b) (hm : m≤c)
    (ha : a+6*t+ext < b+c) (hb : b+6*t+ext < a+c) (hc : c+6*t+ext < a+b)
    (lo : -(ext:Int) ≤ comp a k + comp b l + comp c m)
    (hi : comp a k + comp b l + comp c m ≤ (ext:Int)) :
    t < min k (a-k) ∨ t < min l (b-l) ∨ t < min m (c-m) := by
  unfold comp at lo hi
  by_cases A : k ≤ t <;> by_cases B : l ≤ t <;> by_cases C : m ≤ t <;> omega
#print axioms interior_slot
end LQG.SpinFoam.HierarchicalMagneticWindow
