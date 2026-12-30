import LQG.Canonical.HLLNativeFiniteWords

/-! Full-output finite-core word replacement estimate in the original
HLL regular shell proof. Exact original and smooth comparison Words
act on the same true Peter-Weyl finite core. The escaped support
estimates are paid without projecting intermediate true outputs. -/
namespace LQG.Geometry.HLLCoreWordSpill
open LQG.Canonical.HLLNativeFiniteWords LQG.Canonical.ReducedDustSpinCore
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type} {b : HilbertBasis ι ℂ H}

def applyWord (L : List (Word b)) (x : spinCore b) : spinCore b :=
  match L with
  | [] => x
  | A::As => A.forward (applyWord As x)

/-- Original full products, summed over all differing factors.
At each step bounds are required only on the actual finite-core
difference and actual proxy path, not on the physical unitary state. -/
def spillBudget (L : List (ℝ×ℝ)) : ℝ :=
  match L with
  | [] => 0
  | (B,e)::As => B*spillBudget As+e

def replacementConditions (A C : List (Word b)) (bounds : List (ℝ×ℝ))
    (x : spinCore b) : Prop :=
  match A,C,bounds with
  | [],[],[] => True
  | a::as,c::cs,(B,e)::bs =>
    0≤B ∧ 0≤e ∧
    ‖a.forward (applyWord as x-applyWord cs x)‖≤B*‖applyWord as x-applyWord cs x‖ ∧
    ‖a.forward (applyWord cs x)-c.forward (applyWord cs x)‖≤e ∧
    replacementConditions as cs bs x
  | _,_,_ => False

theorem actual_word_spill (A C : List (Word b)) (bounds : List (ℝ×ℝ))
    (x : spinCore b) (h : replacementConditions A C bounds x) :
    ‖applyWord A x-applyWord C x‖≤spillBudget bounds := by
  induction A generalizing C bounds with
  | nil =>
    cases C <;> cases bounds <;> simp [replacementConditions,applyWord,spillBudget] at *
  | cons a as ih =>
    cases C with
    | nil => simp [replacementConditions] at h
    | cons c cs =>
      cases bounds with
      | nil => simp [replacementConditions] at h
      | cons p ps =>
        rcases p with ⟨B,e⟩
        obtain ⟨hB,he,h0,h1,hrest⟩ := h
        have hrec := ih cs ps hrest
        change ‖a.forward (applyWord as x)-c.forward (applyWord cs x)‖≤B*spillBudget ps+e
        rw [show a.forward (applyWord as x)-c.forward (applyWord cs x) =
          a.forward (applyWord as x-applyWord cs x)+
            (a.forward (applyWord cs x)-c.forward (applyWord cs x)) by rw [map_sub]; abel]
        exact (norm_add_le _ _).trans
          (add_le_add (h0.trans (mul_le_mul_of_nonneg_left hrec hB)) h1)

#print axioms actual_word_spill
end
end LQG.Geometry.HLLCoreWordSpill
