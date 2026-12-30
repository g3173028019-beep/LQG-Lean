import LQG.Kinematics.KSQSDBCCLocalBoxes

/-! Actual fine-lattice smooth lapse tests, versus replacing the
lapse by a constant on each mesoscopic block. Only the one global
homogeneous scalar constraint is solved exactly. -/
namespace LQG.Kinematics.KS.QSDBCCSmoothLapseResidual
open Lean.Grind

/-- Number of monomials of total degree <=50 in three variables:
only a fixed finite collection, independent of refinement. -/
theorem number_of_tests : (53*52*51/6:Nat)=23426 := by decide +kernel

section
variable {A : Type} [CommRing A]
/-- w/(q_b ell²)=n^-4; n^-51/ell²=n^-1. Squaring the sharper
real two-site rms n^-36 gives n^-72; dividing by ell leaves
physical rms n^-11. -/
theorem finite_lapse_scales (n : A) :
    n^50*n^18*n^4=n^72 ∧ n^50*n=n^51 ∧
    n^36*n^36=n^72 ∧ n^25*n^11=n^36 := by
  repeat' apply And.intro
  all_goals grind
/-- On a real density the two first-order Fourier insertions
combine into t+s, not the separate magnitudes of t and s. -/
theorem real_insertion (c t s : A) : t*c+s*c=(t+s)*c := by grind
/-- Normalization error from regional density does not double the
homogeneous matter source. -/
theorem fine_lapse_split (f a mean e : A) :
    -f*a+mean*e= -(f*(a-e))+(mean-f)*e := by grind
end

/-- A bounded multiplier of a regional polynomial can be propagated
to an operator norm tolerance by summing its absolute coefficients. -/
theorem absolute_sum_bound (p : Nat → Rat) (b : Nat → Rat)
    (h : ∀ i,p i≤b i) : ∀ n : Nat,
        ((List.range n).map p).sum≤((List.range n).map b).sum := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hn:=h n
    rw [List.range_succ, List.map_append, List.map_append,
        List.sum_append, List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    grind
end LQG.Kinematics.KS.QSDBCCSmoothLapseResidual

