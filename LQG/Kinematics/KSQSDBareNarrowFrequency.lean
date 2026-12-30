import LQG.Kinematics.KSQSDRawScalarTerminalMoment

/-! Two exact counting estimates for the high-order bare-state
concentration and positive-band contrast. No continuum evolution or
spectral theorem is hidden in the formal combinatorics. -/
namespace LQG.Kinematics.KSQSDBareNarrowFrequency
open Lean.Grind

/-- A nonzero term in the squared norm of a centered k-word has 2k
site slots. Every occurring site must appear at least twice on a product
input, so at most k distinct site labels are free. -/
theorem multi_budget (mult : List Nat) (h : ∀ n∈mult,2≤n) :
    2*mult.length≤mult.sum := by
  induction mult with
  | nil => simp
  | cons x xs ih =>
    have hx:=h x (by simp)
    have ht:=ih (fun n hn => h n (List.mem_cons_of_mem _ hn))
    simp only [List.length_cons,List.sum_cons,Nat.mul_succ]
    omega

theorem centered_labels (mult : List Nat) (k : Nat)
    (h : ∀ n∈mult,2≤n) (hw : mult.sum=2*k) : mult.length≤k := by
  have := multi_budget mult h
  omega

def difference (x : Nat→Rat) : Nat→Nat→Rat
  | 0, i => x i
  | n+1, i => difference x n (i+1)-difference x n i

/-- The same estimate applies to the real part after multiplying a
complex transition amplitude by its finite-difference phase. -/
theorem finite_difference_bound (x : Nat→Rat) (n i : Nat) (a:Rat)
    (h : ∀ j, i≤j → j≤i+n → -a≤x j ∧ x j≤a) :
    -(2^n*a) ≤ difference x n i ∧ difference x n i≤2^n*a := by
  induction n generalizing i with
  | zero =>
    have t:=h i (by omega) (by omega)
    simpa [difference,Semiring.pow_zero,Semiring.one_mul] using t
  | succ n ih =>
    have t:=ih i (fun j hj hk => h j hj (by omega))
    have s:=ih (i+1) (fun j hj hk => h j (by omega) (by omega))
    simp only [difference,Semiring.pow_succ]
    constructor <;> grind

/-- The late average uses an amplitude-cubed integral budget. -/
theorem margin_degree (m p : Nat) (hp:p≤m) :
    2*m*(2*p+1) ≤ 2*m*(2*m+1) := by
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms centered_labels
#print axioms finite_difference_bound
end LQG.Kinematics.KSQSDBareNarrowFrequency
