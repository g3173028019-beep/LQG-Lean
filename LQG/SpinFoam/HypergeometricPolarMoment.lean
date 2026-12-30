import Std
namespace LQG.SpinFoam.HypergeometricPolarMoment
def falling (n : Nat) : Nat → Nat
 | 0 => 1
 | t+1 => falling n t * (n-t)
theorem falling_append (n s t : Nat) : falling n (s+t) = falling n s * falling (n-s) t := by
 induction t with
 | zero => simp [falling]
 | succ t ih =>
   have h : n-(s+t)=(n-s)-t := by omega
   change falling n (s+t)*(n-(s+t)) = falling n s*(falling (n-s) t*(n-s-t))
   rw [ih,h,Nat.mul_assoc]
theorem half_sample (k n t : Nat) (h : 2*k≤n) : 2^t * falling k t ≤ falling n t := by
 induction t with
 | zero => simp [falling]
 | succ t ih =>
   have ht : 2*(k-t)≤n-t := by omega
   calc
    2^(t+1)*falling k (t+1) = (2^t*falling k t)*(2*(k-t)) := by
      simp only [Nat.pow_succ,falling]; ac_rfl
    _ ≤ falling n t*(n-t) := Nat.mul_le_mul ih ht
    _ = _ := rfl
def subs (f : Nat → Nat) : Nat → Nat → Nat
 | 0,s => f s
 | m+1,s => subs f m s + subs f m (s+1)
theorem subsets_cap (f : Nat → Nat) (c m s : Nat)
  (h : ∀ i, s≤i → i≤s+m → f i≤c) : subs f m s≤2^m*c := by
 induction m generalizing s with
 | zero => simpa [subs] using h s (by omega) (by omega)
 | succ m ih =>
   have l := ih s (by intro i u v; apply h i <;> omega)
   have r := ih (s+1) (by intro i u v; apply h i <;> omega)
   simp only [subs,Nat.pow_succ]
   calc
    _ ≤ 2^m*c+2^m*c := Nat.add_le_add l r
    _ = _ := by rw [Nat.mul_assoc,Nat.two_mul,Nat.mul_add]
theorem marked_moment (n k m : Nat) (h : 2*k≤n) :
 subs (fun s => 2^s * falling k s * falling (n-s) (m-s)) m 0 ≤ 2^m*falling n m := by
 apply subsets_cap
 intro i _ hi
 have hi' : i≤m := by omega
 calc
  _ ≤ falling n i*falling (n-i) (m-i) := Nat.mul_le_mul_right _ (half_sample k n i h)
  _ = falling n (i+(m-i)) := (falling_append n i (m-i)).symm
  _ = _ := by rw [show i+(m-i)=m by omega]
#print axioms marked_moment
end LQG.SpinFoam.HypergeometricPolarMoment
