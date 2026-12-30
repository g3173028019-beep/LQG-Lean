import LQG.Kinematics.KSQSDUnconfinedClockJets

/-! Exact noncommuting readout algebra and the scalar Markov estimate
for genuine instantaneous proper rate. The infinite-dimensional form
domain and the comparison with elapsed duration are addressed in the note. -/
namespace LQG.Kinematics.KSQSDInfiniteRateReadout
open Lean.Grind

/-- E is the terminal finite-rate projector; Z its complement.
No commutation with the geometry effect X is used. -/
theorem terminal_loss {R : Type} [Semiring R] (E Z X : R) (h : E+Z=1) :
    X=E*X*E+(E*X*Z+Z*X) := by
  calc
    X=(E+Z)*X := by rw [h,Semiring.one_mul]
    _=E*X+Z*X := by rw [Semiring.right_distrib]
    _=E*X*(E+Z)+Z*X := by rw [h,Semiring.mul_one]
    _=_ := by rw [Semiring.left_distrib,Semiring.add_assoc]

/-- Each pair is (sqrt(rate), spectral weight). -/
def tail (s : Rat) : List (Rat×Rat) → Rat
  | [] => 0
  | (a,w)::l => (if s≤a then w else 0)+tail s l

def halfMoment : List (Rat×Rat) → Rat
  | [] => 0
  | (a,w)::l => a*w+halfMoment l

/-- Atomic spectral simple functions give the same tail inequality
as the limiting positive measure, without squaring an operator order. -/
theorem markov_half (s : Rat) (l : List (Rat×Rat))
    (h : ∀ z∈l, 0≤z.1 ∧ 0≤z.2) :
    s*tail s l ≤ halfMoment l := by
  induction l with
  | nil => simp [tail,halfMoment,Semiring.mul_zero]
  | cons z l ih =>
    obtain ⟨a,w⟩:=z
    have hz:=h (a,w) (by simp)
    have ht:=ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    change 0≤a ∧ 0≤w at hz
    simp only [tail,halfMoment,Semiring.left_distrib]
    by_cases hh : s≤a
    · have hp:=OrderedRing.mul_nonneg (show 0≤a-s by grind) hz.2
      simp only [if_pos hh]
      grind
    · have hp:=OrderedRing.mul_nonneg hz.1 hz.2
      simp only [if_neg hh,Semiring.mul_zero]
      grind

/-- Two independent end gates perturb an existing positive average by
at most their norm losses. E and X need not commute. -/
theorem retaining_margin (first last old current : Rat)
    (h₁ : 0≤first) (h₂ : 0≤last) (margin : 8*(first+last)≤old)
    (loss : old-current≤2*(first+last)) : 3*old≤4*current := by grind

#print axioms terminal_loss
#print axioms markov_half
#print axioms retaining_margin
end LQG.Kinematics.KSQSDInfiniteRateReadout
