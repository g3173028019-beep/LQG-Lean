import Std.Tactic

/-! Log-energy resolution averaging for the physical zero constraint.
The discrete statement is exact on every grid, with *all* starts,
widths and positive response measurements. It bounds the difference
from every normalized shift mixture by its first displacement moment,
not by the size of the spectral window. -/
namespace LQG.Phenomenology.ExponentialLogRiggingAverage
open Lean.Grind

def accum (f : Int → Rat) (z : Int) (L : Nat) : Rat :=
  match L with
  | 0 => 0
  | m+1 => f z+accum f (z+1) m

theorem move_one (f : Int → Rat) (z : Int) (L : Nat) :
    accum f (z+1) L-accum f z L=f (z+(L:Int))-f z := by
  induction L generalizing z with
  | zero => simp only [accum]; simp; grind
  | succ m ih =>
    have t := ih (z+1)
    have ix : (z+1)+(m:Int)=z+((m+1:Nat):Int) := by omega
    rw [ix] at t
    simp only [accum]; grind

private theorem cast_s (n : Nat) : (↑(n+1):Rat)=(n:Rat)+1 := by
  rw [Rat.natCast_add]; rfl

theorem forward (f : Int → Rat) (B : Rat) (hb : ∀n,0≤f n ∧ f n≤B)
    (z : Int) (L d : Nat) :
    -B*(d:Rat)≤accum f (z+(d:Int)) L-accum f z L ∧
    accum f (z+(d:Int)) L-accum f z L≤B*(d:Rat) := by
  induction d with
  | zero => simp; grind
  | succ d ih =>
    have edge := move_one f (z+(d:Int)) L
    have lo := hb (z+(d:Int))
    have hi := hb ((z+(d:Int))+(L:Int))
    have ix : (z+(d:Int))+1=z+((d+1:Nat):Int) := by omega
    rw [ix] at edge
    rw [cast_s]; grind

inductive Direction where
  | up (steps : Nat)
  | down (steps : Nat)

def start (z : Int) (d : Direction) : Int :=
  match d with | .up n => z+(n:Int) | .down n => z-(n:Int)
def travel (d : Direction) : Rat :=
  match d with | .up n => (n:Rat) | .down n => (n:Rat)

theorem shifted_bound (f : Int → Rat) (B : Rat) (hb : ∀n,0≤f n ∧ f n≤B)
    (z : Int) (L : Nat) (d : Direction) :
    -B*travel d≤accum f (start z d) L-accum f z L ∧
    accum f (start z d) L-accum f z L≤B*travel d := by
  cases d with
  | up n => exact forward f B hb z L n
  | down n =>
    have t := forward f B hb (z-(n:Int)) L n
    have ix : z-(n:Int)+(n:Int)=z := by omega
    rw [ix] at t
    simp only [travel,start]; grind

structure Bin where
  weight : Rat
  move : Direction

def normalization (bins : List Bin) : Rat :=
  (bins.map Bin.weight).sum
def moment (bins : List Bin) : Rat :=
  (bins.map (fun b=>b.weight*travel b.move)).sum
def mixture (bins : List Bin) (f : Int → Rat) (z : Int) : Rat :=
  (bins.map (fun b=>b.weight*f (start z b.move))).sum

theorem accum_linear (f g : Int → Rat) (c : Rat) (z : Int) (L : Nat) :
    accum (fun n=>c*f n+g n) z L=c*accum f z L+accum g z L := by
  induction L generalizing z with
  | zero => simp [accum] <;> grind
  | succ m ih => simp only [accum,ih]; grind

theorem accum_shift (f : Int → Rat) (d : Direction) (z : Int) (L : Nat) :
    accum (fun n=>f (start n d)) z L=accum f (start z d) L := by
  induction L generalizing z with
  | zero => rfl
  | succ m ih =>
    have ix : start (z+1) d=start z d+1 := by cases d <;> simp [start] <;> omega
    simp only [accum,ih,ix]

theorem accum_zero (z : Int) (L : Nat) : accum (fun _=>0) z L=0 := by
  induction L generalizing z with
  | zero => rfl
  | succ m ih => simp only [accum,ih]; grind

theorem mixture_bound (bins : List Bin) (hp : ∀b∈bins,0≤b.weight)
    (f : Int → Rat) (B : Rat) (hb : ∀n,0≤f n ∧ f n≤B) (z : Int) (L : Nat) :
    -B*moment bins≤accum (mixture bins f) z L-normalization bins*accum f z L ∧
    accum (mixture bins f) z L-normalization bins*accum f z L≤B*moment bins := by
  induction bins with
  | nil =>
    have e : mixture [] f=(fun _=>0) := rfl
    rw [e,accum_zero]
    simp [moment,normalization] <;> grind
  | cons b bs ih =>
    have tail := ih (by intro t h; exact hp t (List.mem_cons_of_mem _ h))
    have non := hp b (by simp)
    have q := shifted_bound f B hb z L b.move
    have low := Rat.mul_le_mul_of_nonneg_left q.1 non
    have high := Rat.mul_le_mul_of_nonneg_left q.2 non
    have e : mixture (b::bs) f=(fun n=>b.weight*f (start n b.move)+mixture bs f n) := rfl
    rw [e,accum_linear,accum_shift]
    simp only [moment,normalization,List.map_cons,List.sum_cons] at tail ⊢
    grind

/-- Clearing the averaging length: the discrepancy of the two
*averages* is at most B times the first absolute shift moment/L.
No assumption that individual sharp windows converge is made. -/
theorem same_log_mean (bins : List Bin) (hp : ∀b∈bins,0≤b.weight)
    (hn : normalization bins=1) (f : Int→Rat) (B : Rat)
    (hb : ∀n,0≤f n ∧ f n≤B) (z : Int) (L : Nat) :
    -B*moment bins≤accum (mixture bins f) z L-accum f z L ∧
    accum (mixture bins f) z L-accum f z L≤B*moment bins := by
  have h := mixture_bound bins hp f B hb z L
  rw [hn] at h; grind

end LQG.Phenomenology.ExponentialLogRiggingAverage
