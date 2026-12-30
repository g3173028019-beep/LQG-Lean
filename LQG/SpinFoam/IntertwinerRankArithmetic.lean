import Std

/-! Exact symmetric rank criterion for the four-valent SU(2)
intertwiner channel, using doubled spins. For an internal tetrahedron
of the two-vertex self-energy foam, three labels fluctuate while the
fourth (exterior) is fixed. This criterion proves a uniform rank cap
independent of all internal labels, and determines the precise
region where all exterior magnetic channels are available. The
identification with the project's physical tensor invariant dimension
is provided by its existing EdgeChannelInterval theorem; these are the
arithmetical consequences with independent stock-Lean proofs. -/
namespace LQG.SpinFoam.ChannelArithmetic

def lower (a b c d : Nat) : Nat :=
  max (max (a-b) (b-a)) (max (c-d) (d-c))

def upper (a b c d : Nat) : Nat := min (a+b) (c+d)

def rank (a b c d : Nat) : Nat :=
  if (a+b+c+d)%2=0 ∧ lower a b c d≤upper a b c d
  then (upper a b c d-lower a b c d)/2+1 else 0

def margins (a b c d r : Nat) : Prop :=
  r≤a ∧ r≤b ∧ r≤c ∧ r≤d ∧
  a+2*r≤b+c+d ∧ b+2*r≤a+c+d ∧
  c+2*r≤a+b+d ∧ d+2*r≤a+b+c

theorem interval_width_iff (a b c d r : Nat) :
    lower a b c d+2*r≤upper a b c d ↔ margins a b c d r := by
  unfold lower upper margins
  omega

theorem rank_le_upper (a b c d : Nat) : rank a b c d ≤ d+1 := by
  unfold rank
  split <;> rename_i h
  · have h1 : upper a b c d ≤ c+d := Nat.min_le_right _ _
    have h2 : c-d ≤ lower a b c d := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    omega
  · omega

theorem rank_gt_iff (a b c d r : Nat) :
    r < rank a b c d ↔ (a+b+c+d)%2=0 ∧ margins a b c d r := by
  unfold rank
  by_cases h : (a+b+c+d)%2=0 ∧ lower a b c d≤upper a b c d
  · rw [if_pos h,←interval_width_iff]
    omega
  · rw [if_neg h,←interval_width_iff]
    omega

def minSpin (a b c d : Nat) : Nat := min (min a b) (min c d)
def maxSpin (a b c d : Nat) : Nat := max (max a b) (max c d)

theorem margins_symmetric (a b c d r : Nat) :
    margins a b c d r ↔ r ≤ minSpin a b c d ∧ 2*(maxSpin a b c d+r) ≤ a+b+c+d := by
  unfold margins minSpin maxSpin
  omega

theorem full_symmetric_rank (a b c d : Nat) :
    rank a b c d =
    if (a+b+c+d)%2=0 ∧ 2*maxSpin a b c d≤a+b+c+d then
      min (minSpin a b c d) ((a+b+c+d)/2-maxSpin a b c d)+1 else 0 := by
  let u := min (minSpin a b c d) ((a+b+c+d)/2-maxSpin a b c d)
  have ht (r : Nat) : r < rank a b c d ↔
      (a+b+c+d)%2=0 ∧ r ≤ minSpin a b c d ∧ 2*(maxSpin a b c d+r) ≤ a+b+c+d := by
    rw [rank_gt_iff,margins_symmetric]
  by_cases h : (a+b+c+d)%2=0 ∧ 2*maxSpin a b c d≤a+b+c+d
  · rw [if_pos h]
    change rank a b c d = u+1
    have L : u < rank a b c d := (ht u).mpr ⟨h.1,by unfold u;omega,by unfold u;omega⟩
    have U : ¬u+1 < rank a b c d := by
      intro hn
      obtain ⟨_,hm,hM⟩ := (ht (u+1)).mp hn
      unfold u at hm hM
      omega
    omega
  · rw [if_neg h]
    have E : ¬0 < rank a b c d := by
      intro hn
      obtain ⟨hp,_,hm⟩ := (ht 0).mp hn
      exact h ⟨hp,by omega⟩
    omega

theorem saturation_iff (a b c d : Nat) :
    rank a b c d = d+1 ↔
    (a+b+c+d)%2=0 ∧ d≤a ∧ d≤b ∧ d≤c ∧
    a+d≤b+c ∧ b+d≤a+c ∧ c+d≤a+b := by
  have H := rank_gt_iff a b c d d
  have B := rank_le_upper a b c d
  unfold margins at H
  omega

theorem vacuum_leg (a b c : Nat) :
    rank a b c 0 = (if (a+b+c)%2=0 ∧ a≤b+c ∧ b≤a+c ∧ c≤a+b then 1 else 0) := by
  have B := rank_le_upper a b c 0
  have H := rank_gt_iff a b c 0 0
  unfold margins at H
  by_cases hh : (a+b+c)%2=0 ∧ a≤b+c ∧ b≤a+c ∧ c≤a+b
  · rw [if_pos hh]
    omega
  · rw [if_neg hh]
    omega

#print axioms rank_gt_iff
#print axioms full_symmetric_rank
#print axioms saturation_iff
#print axioms vacuum_leg
end LQG.SpinFoam.ChannelArithmetic
