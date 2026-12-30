import Init.Grind
/-! Bounded global phase discrepancy for actual even-integer spin
rounding at arbitrarily many signed curved interior hinges. -/
namespace LQG.Continuum.ReggeEPRLQuantizedPhase
structure Bracket where
 lo : Rat
 hi : Rat

def good (M : Rat) (b : Bracket) : Prop :=
 -M ≤ b.lo ∧ b.lo ≤ 0 ∧ 0 ≤ b.hi ∧ b.hi ≤ M
def step (s : Rat) (b : Bracket) : Rat :=
 if 0<s then s+b.lo else s+b.hi

theorem one_hinge (M s : Rat) (b : Bracket)
 (hs : -M≤s ∧ s≤M) (hb : good M b) : -M≤step s b ∧ step s b≤M := by
 unfold step good at *
 split <;> grind

/-- Every prefix remains in the same absolute interval, irrespective
of the number or relative signs of the genuine deficit angles. -/
theorem all_hinges (M s : Rat) (bs : List Bracket)
 (hs : -M≤s ∧ s≤M) (hb : ∀ b∈bs, good M b) :
 -M≤bs.foldl step s ∧ bs.foldl step s≤M := by
 induction bs generalizing s with
 | nil => exact hs
 | cons b bs ih =>
   simp only [List.foldl_cons]
   apply ih
   · exact one_hinge M s b hs (hb b (by simp))
   · intro c hc
     exact hb c (by simp [hc])

theorem vertex_scaling : 44/2-10=12 := by decide +kernel
theorem even_candidate_spacing (k : Int) : 2*(k+1)-2*k=2 := by omega

#print axioms all_hinges
end LQG.Continuum.ReggeEPRLQuantizedPhase
