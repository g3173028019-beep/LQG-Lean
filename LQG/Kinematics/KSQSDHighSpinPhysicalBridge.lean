import Std.Tactic

/-! Arbitrary finite fundamental spin-shift budget and exact
label orthogonality for the original QSD source-point sector. -/
namespace LQG.Kinematics.KS.QSDHighSpinPhysicalBridge

inductive Reach : Nat → Nat → Nat → Prop
  | zero (n : Nat) : Reach 0 n n
  | next {k n m p : Nat} : Reach k n m →
      (p=m+1 ∨ m=p+1) → Reach (k+1) n p

/-- The exact triangular budget at every depth of fundamental
matrix multiplication. Doubled spins are used. -/
theorem shift_budget {k n m : Nat} (h:Reach k n m) :
    n≤m+k ∧ m≤n+k := by
  induction h with
  | zero n => omega
  | next h step ih =>
    rcases step with h|h <;> omega

theorem high_color_survives {k n m : Nat}
    (h:Reach k n m) (hn:n>k+1) : m>1 := by
  have hb:=shift_budget h
  omega

def spinCompatible : List Nat → List Nat → Bool
  | [],[] => true
  | a::as,b::bs => (a==b) && spinCompatible as bs
  | _,_ => false

/-- Literal Peter-Weyl label compatibility on a common actual
refinement; a newly emitted fundamental link cannot occur in an
all-high target. -/
theorem compatible_labels (xs ys : List Nat) :
    spinCompatible xs ys=true → xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => intro _; rfl
    | cons y ys => simp [spinCompatible]
  | cons x xs ih =>
    cases ys with
    | nil => simp [spinCompatible]
    | cons y ys =>
      intro h
      simp only [spinCompatible,Bool.and_eq_true,beq_iff_eq] at h
      rcases h with ⟨hxy,hrest⟩
      rw [hxy,ih ys hrest]

theorem emitted_fundamental_orthogonal (target output : List Nat)
    (hhigh:∀ j∈target,j>1) (hnew:1∈output) :
    spinCompatible target output=false := by
  cases hc:spinCompatible target output with
  | false => rfl
  | true =>
    have he:=compatible_labels target output hc
    have hmem:1∈target := by rw [he]; exact hnew
    have hh:=hhigh 1 hmem
    omega

end LQG.Kinematics.KS.QSDHighSpinPhysicalBridge
