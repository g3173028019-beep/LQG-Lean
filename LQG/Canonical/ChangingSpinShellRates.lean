import LQG.Canonical.ChangingSpinHistoryCounts
import LQG.Canonical.ChangingSpinCutMoment
import LQG.Canonical.ChangingSpinHighMoment
/-! Evaluation of the first omitted even return moment by a terminal-spin
recurrence, although graph words with equal spin remain distinct. The
reduction here works because each omitted closed path is precisely a simple
outgoing path followed by its reverse. It is not a reduction of the entire
Hamiltonian or a Markov transition rule. The high-spin edge squares at
s=2j are s²(s+2)/(8(s+1)) and s(s+2)²/(8(s+1)); the j=1/2 boundary instead
has squares 1/24 and 1/12. -/
namespace LQG.Canonical.ShellRates
open Lean.Grind
abbrev Word:=ChangingSpinHistory.Word
abbrev twice:=ChangingSpinHistory.twice
def next (s:Nat) (b:Bool) : Nat := if b then max 2 s+1 else max 2 s-1
theorem true_next (p:Word) (b:Bool) : twice (b::p)=next (twice p) b := by cases b <;>rfl

def shell {K:Type} [OfNat K 1] [Mul K] [Add K] (r:Nat→Bool→K) : Nat→Nat→K
  | 0,_ => 1
  | k+1,s => r s true*shell r k (next s true)+r s false*shell r k (next s false)

theorem compress {K:Type} [CommSemiring K] (a:Word→Bool→K) (r:Nat→Bool→K)
    (physical:∀p b,a p b*a p b=r (twice p) b) (k:Nat) (p:Word) :
    HistoryPower.squares a k p=shell r k (twice p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [HistoryPower.squares,shell,physical,ih,true_next]

def N (s:Nat) (b:Bool) := if s<2 then (if b then 1 else 2) else s*(s+2)*(if b then s else s+2)
def D (s:Nat) := if s<2 then 24 else 8*(s+1)
def rate (s:Nat) (b:Bool) : Rat := (N s b:Rat)/(D s:Rat)

theorem all_positive (s:Nat) (b:Bool) : 0<rate s b := by
  unfold rate
  rw [Rat.div_def]
  apply Rat.mul_pos
  · apply Rat.natCast_pos.mpr
    unfold N;split
    · cases b <;>decide
    · rename_i h
      apply Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
      cases b <;>simp <;>omega
  · apply Rat.inv_pos.mpr;apply Rat.natCast_pos.mpr
    unfold D;split
    · decide
    · exact Nat.mul_pos (by decide) (by omega)

theorem no_zero_shell (n s:Nat) : 0<shell rate n s := by
  induction n generalizing s with
  | zero => change (0:Rat)<1; decide
  | succ n ih =>
    have a:=Rat.mul_pos (all_positive s true) (ih (next s true))
    have b:=Rat.mul_pos (all_positive s false) (ih (next s false))
    have e:=Rat.add_lt_add_right (c:=rate s false*shell rate n (next s false)) |>.mpr a
    simp only [Rat.zero_add] at e
    change 0<_+_
    grind

/-- Exact checks of bare first-lost moments at powers 2,4,6. These are
independent of g. In particular the nontrivial j=1/2 boundary has not been
silently replaced by the high-spin formula. -/
theorem first_three :
    shell rate 1 1=1/8 ∧ shell rate 2 1=1/6 ∧ shell rate 3 1=323/576 := by decide +kernel

/-- Retain only the all-raising descendant to compare with the shell.
Nonnegativity, not a spectral positivity assumption, is sufficient. -/
def top : Nat→Nat→Rat
  | 0,_ => 1
  | n+1,s => rate s true*top n (next s true)

theorem ray_le (n s:Nat) : top n s ≤ shell rate n s := by
  induction n generalizing s with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have h:=Rat.mul_le_mul_of_nonneg_left (ih (next s true)) (Rat.le_of_lt (all_positive s true))
    have b:=Rat.mul_pos (all_positive s false) (no_zero_shell n (next s false))
    have j:=Rat.add_le_add_left (c:=rate s true*shell rate n (next s true)) |>.mpr (Rat.le_of_lt b)
    simp only [Rat.add_zero] at j
    exact Rat.le_trans h j
#print axioms compress
#print axioms first_three
#print axioms no_zero_shell
#print axioms ray_le
end LQG.Canonical.ShellRates
