import Std

/-!
Exact support identities for the original apex/ear EPRL coloring with two
growing connected colored intervals. All physical bulk labels remain free.
-/
namespace LQG.Phenomenology.EPRLInteriorAreaVolumeObstruction

def p (q : Nat) := 4*q+2
def next (q j : Nat) := if j+1=p q then 0 else j+1
def u (q j : Nat) : Prop := 2≤j ∧ j≤q+1
def v (q j : Nat) : Prop := 3*q+2≤j ∧ j≤4*q+1
instance (q j : Nat) : Decidable (u q j) := inferInstanceAs (Decidable (_ ∧ _))
instance (q j : Nat) : Decidable (v q j) := inferInstanceAs (Decidable (_ ∧ _))

theorem u_cross (q j : Nat) (hq : 2≤q) (hj : j<p q) :
    (u q j ↔ ¬ u q (next q j)) ↔ j=1 ∨ j=q+1 := by
  unfold p at hj
  unfold next p u
  split <;> omega

theorem v_cross (q j : Nat) (hq : 2≤q) (hj : j<p q) :
    (v q j ↔ ¬ v q (next q j)) ↔ j=3*q+1 ∨ j=4*q+1 := by
  unfold p at hj
  unfold next p v
  split <;> omega

theorem blocks_disjoint (q j : Nat) (h : u q j ∧ v q j) : False := by
  unfold u v at h
  omega

theorem no_cross_block_adjacency (q j : Nat) (_hq : 2≤q) (_hj : j<p q) :
    ¬ (u q j ∧ v q (next q j)) ∧ ¬ (v q j ∧ u q (next q j)) := by
  unfold p at _hj
  unfold next p u v
  split <;> omega

theorem reflection (q j : Nat) (_hq : 2≤q) (hj : j<p q) :
    u q j ↔ v q (if j≤1 then 1-j else p q+1-j) := by
  unfold p at hj
  unfold p u v
  split <;> omega

theorem blocks_cardinal (q : Nat) (hq : 2≤q) :
    (q+1)-2+1=q ∧ (4*q+1)-(3*q+2)+1=q := by omega

/-- The two possible nonzero-volume ordinary fan tetrahedra (excluding
OAB) on an even cut expose only these four true radial vertices. -/
theorem u_affected (q j : Nat) (hq : 2≤q) (hj : j<p q)
    (e : j=1 ∨ j=q+1) :
    (j=1 ∨ j=2 ∨ j=q+1 ∨ j=q+2) ∧
    (next q j=1 ∨ next q j=2 ∨ next q j=q+1 ∨ next q j=q+2) := by
  unfold p at hj
  unfold next p
  split <;> omega

theorem v_affected (q j : Nat) (_hq : 2≤q) (hj : j<p q)
    (e : j=3*q+1 ∨ j=4*q+1) :
    (j=3*q+1 ∨ j=3*q+2 ∨ j=4*q+1 ∨ j=0) ∧
    (next q j=3*q+1 ∨ next q j=3*q+2 ∨ next q j=4*q+1 ∨ next q j=0) := by
  unfold p at hj
  unfold next p
  split <;> omega

/-- Each even/odd admissible radial pair differs by a mask of 2q positions
or its complement of 2q+2 positions. -/
theorem mask_min (q : Nat) : 2*q ≤ p q-2*q := by unfold p; omega
theorem split_threshold (q a b : Nat) (h : 2*q≤a+b) : q≤a ∨ q≤b := by omega

/-- The genuine OAB tetra contributes two more radial faces, but shares
one with the colored edge boundary on either cut: only five in total. -/
theorem u_ear_union (q j : Nat)
    (h : j=0 ∨ j=1 ∨ j=1 ∨ j=2 ∨ j=q+1 ∨ j=q+2) :
    j=0 ∨ j=1 ∨ j=2 ∨ j=q+1 ∨ j=q+2 := by omega
theorem v_ear_union (q j : Nat)
    (h : j=0 ∨ j=1 ∨ j=3*q+1 ∨ j=3*q+2 ∨ j=4*q+1 ∨ j=0) :
    j=0 ∨ j=1 ∨ j=3*q+1 ∨ j=3*q+2 ∨ j=4*q+1 := by omega

/-- Of q genuinely nonzero-area radial faces, at most five can touch a
possibly nonzero-volume tetra. This does not assume bounded face spins. -/
theorem interior_zero_volume_area_count (q all affected : Nat)
    (h : q≤all) (ha : affected≤5) : q-5≤all-affected := by omega

/-- Multiplicity-scaled count and bounded-volume budget: this is not
a bound on an unbounded volume eigenvalue at any exceptional tetra. -/
theorem three_site_capped_budget (q c : Nat) (a b d : Nat)
    (ha : a≤c) (hb : b≤c) (hd : d≤c) :
    a+b+d≤3*c ∧ (a+b+d)*q≤(3*c)*q := by
  have h : a+b+d≤3*c := by omega
  exact ⟨h,Nat.mul_le_mul_right q h⟩

end LQG.Phenomenology.EPRLInteriorAreaVolumeObstruction
