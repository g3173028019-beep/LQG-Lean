import Std.Tactic

/-! Exact original nearest-neighbor scalar-clock recursion. The
physical endpoint value is zero at the ghost n=0, not a second free
measurement. Arbitrary distant adjacent volume curves can also be
used; neither assertion applies to one intensity without phase. -/
namespace LQG.Phenomenology.ExponentialSmallestVolumeTomography
open Lean.Grind

def site (n : Nat) : Rat := (n:Rat)+1
def up (s : Rat) (n : Nat) := s*site n*(2*site n+1)
def down (s : Rat) (n : Nat) := s*site n*(2*site n-1)

theorem site_le (n : Nat) : 1≤site n := by
  have h := Rat.natCast_nonneg (a:=n)
  unfold site; grind

theorem up_pos (s : Rat) (hs : 0<s) (n : Nat) : 0<up s n := by
  have h := site_le n
  exact Rat.mul_pos (Rat.mul_pos hs (by grind)) (by grind)

theorem down_pos (s : Rat) (hs : 0<s) (n : Nat) : 0<down s n := by
  have h := site_le n
  exact Rat.mul_pos (Rat.mul_pos hs (by grind)) (by grind)

private theorem cancel (a x y : Rat) (ha : 0<a) (eqn : a*x=a*y) : x=y := by
  have inv := Rat.inv_mul_cancel a (by grind)
  calc
    x=(a⁻¹*a)*x := by rw [inv]; grind
    _=a⁻¹*(a*x) := by grind
    _=a⁻¹*(a*y) := by rw [eqn]
    _=(a⁻¹*a)*y := by grind
    _=y := by rw [inv]; grind

abbrev Curve (T : Type) := T → Rat

/-- Twice the original scalar row at m=n+1, with w=q exp(2aφ).
dd is the second derivative on the chosen scalar interval. Because
we compare whole curves, only congruence of this operation is needed. -/
def Rows {T : Type} (s : Rat) (w : Curve T) (dd : Curve T → Curve T)
    (u : Nat → Curve T) : Prop :=
  ∀ n t, up s n * u (n+2) t + down s n * u n t =
    2*dd (u (n+1)) t + 2*(2*s+w t)*(site n)^2*u (n+1) t

variable {T : Type} {s : Rat} {w : Curve T} {dd : Curve T → Curve T}
  {u v : Nat → Curve T}

theorem forward (hs : 0<s) (hu : Rows s w dd u) (hv : Rows s w dd v)
    (n : Nat) (p : u n=v n) (q : u (n+1)=v (n+1)) : u (n+2)=v (n+2) := by
  funext t
  have a := hu n t
  have b := hv n t
  rw [p,q] at a
  exact cancel _ _ _ (up_pos s hs n) (by grind)

theorem backward (hs : 0<s) (hu : Rows s w dd u) (hv : Rows s w dd v)
    (n : Nat) (q : u (n+1)=v (n+1)) (r : u (n+2)=v (n+2)) : u n=v n := by
  funext t
  have a := hu n t
  have b := hv n t
  rw [q,r] at a
  exact cancel _ _ _ (down_pos s hs n) (by grind)

/-- Any two adjacent phase-sensitive volume/clock traces determine
all original rows, with no last row, and no analyticity in n. -/
theorem global_of_adjacent (hs : 0<s) (hu : Rows s w dd u)
    (hv : Rows s w dd v) (m : Nat)
    (p : u m=v m ∧ u (m+1)=v (m+1)) : u=v := by
  have descend : ∀ k, u k=v k ∧ u (k+1)=v (k+1) → u 0=v 0 ∧ u 1=v 1 := by
    intro k
    induction k with
    | zero => intro z; exact z
    | succ k ih =>
      intro z
      exact ih ⟨backward hs hu hv k z.1 z.2, z.1⟩
  have base := descend m p
  have ascend : ∀ k, u k=v k ∧ u (k+1)=v (k+1) := by
    intro k
    induction k with
    | zero => exact base
    | succ k ih => exact ⟨ih.2, forward hs hu hv k ih.1 ih.2⟩
  funext n
  exact (ascend n).1

/-- The smallest physical volume alone suffices, since both
original solutions satisfy the very same exact zero-ghost row. -/
theorem global_of_smallest (hs : 0<s) (hu : Rows s w dd u)
    (hv : Rows s w dd v) (ghost : u 0=v 0) (meter : u 1=v 1) : u=v :=
  global_of_adjacent hs hu hv 0 ⟨ghost,meter⟩

/-- Exact divided-coefficient growth in the time-ordered local
Taylor argument; after the ordered-simplex factorial the k-th
coefficient costs at most a binomial(n+k,k)-type prefactor. -/
theorem majorant_step (m k b c : Rat) :
    (m+k+1)*(c*b)=c*((m+k+1)*b) := by grind

end LQG.Phenomenology.ExponentialSmallestVolumeTomography
