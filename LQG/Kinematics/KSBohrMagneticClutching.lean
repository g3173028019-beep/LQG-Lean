import Std.Tactic

/-! Magnetic clutching integers for the real-frequency/Bohr
alternative and finite fractional-charge alphabets. -/
namespace LQG.Kinematics.KS.BohrMagneticClutching
open Lean.Grind

private theorem too_large_factor (k a : Int) (d : Nat)
    (h : k=(d:Int)*a) (hd : k.natAbs<d) : k=0 := by
  by_cases ha : a=0
  · simpa [ha] using h
  · have e := congrArg Int.natAbs h
    have ec : k.natAbs=d*a.natAbs := by simpa [Int.natAbs_mul] using e
    have hp := Int.natAbs_pos.mpr ha
    have hm := Nat.mul_le_mul_left d (show 1≤a.natAbs by omega)
    simp only [Nat.mul_one] at hm
    omega

theorem dyadic_level (w : Nat → Int) (h : ∀ n, w n=2*w (n+1)) (n : Nat) :
    w 0=((2^n:Nat):Int)*w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ((2^n:Nat):Int)*(2*w (n+1)) := by rw [← h n]; exact ih
      _ = _ := by rw [Nat.pow_succ,Int.natCast_mul]; grind

/-- No winding can persist at the visible electric frequency if
the same clutching loop must also have every dyadic root frequency. -/
theorem dyadic_zero (w : Nat → Int) (h : ∀ n, w n=2*w (n+1)) : w 0=0 := by
  exact too_large_factor (w 0) (w ((w 0).natAbs)) (2^(w 0).natAbs)
    (dyadic_level w h ((w 0).natAbs)) Nat.lt_two_pow_self

def iter {X : Type} (half : X→X) (x : X) : Nat → X
  | 0 => x
  | n+1 => half (iter half x n)

theorem all_halvable_characters_zero {X : Type} (w : X→Int) (half : X→X)
    (h : ∀x,w x=2*w (half x)) (x : X) : w x=0 := by
  exact dyadic_zero (fun n => w (iter half x n)) (fun n => h (iter half x n))

/-- At finite denominator d, a nonzero retained monopole k can
admit that charge spacing only when d≤|k|. -/
theorem finite_denominator_bound (k z : Int) (d : Nat)
    (h : k=(d:Int)*z) (hn : k≠0) : d≤k.natAbs := by
  by_cases hle : d≤k.natAbs
  · exact hle
  · exact False.elim (hn (too_large_factor k z d h (by omega)))

end LQG.Kinematics.KS.BohrMagneticClutching
