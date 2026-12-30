import Lean

/-! Actual pointwise-fixed half disk, relative face Gauss parity and
complete SU(2) side-coupling availability at a common high radial
seam datum. Kinematic routing does not imply nonzero amplitudes. -/
namespace LQG.SpinFoam.HalfGaussRouting
open Lean.Grind

def halfFaces : List (Nat×Nat×Nat) := [(1,3,7),(1,3,11),(1,5,7),(1,5,13),(1,9,11),(1,9,13),(4,5,7),(4,5,13),(4,12,13),(8,9,11),(8,9,13),(8,12,13)]
def halfEdges : List (Nat×Nat) := [(1,3),(1,5),(1,7),(1,9),(1,11),(1,13),(3,7),(3,11),(4,5),(4,7),(4,12),(4,13),(5,7),(5,13),(8,9),(8,11),(8,12),(8,13),(9,11),(9,13),(12,13)]
def seamEdges : List (Nat×Nat) := [(3,7),(3,11),(4,7),(4,12),(8,11),(8,12)]

def potential (d : Nat→Nat→Int) (x : Nat) : Int :=
   if x=1 then d 1 3 % 2 else
   if x=5 then d 5 7 % 2 else
   if x=9 then d 9 11 % 2 else
   if x=13 then d 4 13 % 2 else 0

theorem potential_bit (d : Nat→Nat→Int) (x : Nat) :
    0≤potential d x ∧ potential d x≤1 := by
  unfold potential
  split <;> rename_i h1
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

/-- This actual half disk has no relative parity obstruction: any
closed spin-label difference that vanishes on the common seam is the
coboundary of the four interior radial parity bits. -/
theorem half_relative_parity (d : Nat→Nat→Int)
    (hF : ∀ x y z, (x,y,z)∈halfFaces → (d x y+d x z+d y z)%2=0)
    (hB : ∀ x y, (x,y)∈seamEdges → d x y%2=0) :
    ∀ e, e∈halfEdges → d e.1 e.2%2=(potential d e.1+potential d e.2)%2 := by
  have h_3_7 : d 3 7%2=(potential d 3+potential d 7)%2 := by
    have hb:=hB 3 7 (by decide)
    clear hF hB
    simp [potential] <;> omega
  have h_3_11 : d 3 11%2=(potential d 3+potential d 11)%2 := by
    have hb:=hB 3 11 (by decide)
    clear hF hB h_3_7
    simp [potential] <;> omega
  have h_4_7 : d 4 7%2=(potential d 4+potential d 7)%2 := by
    have hb:=hB 4 7 (by decide)
    clear hF hB h_3_7 h_3_11
    simp [potential] <;> omega
  have h_4_12 : d 4 12%2=(potential d 4+potential d 12)%2 := by
    have hb:=hB 4 12 (by decide)
    clear hF hB h_3_7 h_3_11 h_4_7
    simp [potential] <;> omega
  have h_8_11 : d 8 11%2=(potential d 8+potential d 11)%2 := by
    have hb:=hB 8 11 (by decide)
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12
    simp [potential] <;> omega
  have h_8_12 : d 8 12%2=(potential d 8+potential d 12)%2 := by
    have hb:=hB 8 12 (by decide)
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12 h_8_11
    simp [potential] <;> omega
  have h_1_3 : d 1 3%2=(potential d 1+potential d 3)%2 := by
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12 h_8_11 h_8_12
    simp [potential] <;> omega
  have h_5_7 : d 5 7%2=(potential d 5+potential d 7)%2 := by
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12 h_8_11 h_8_12 h_1_3
    simp [potential] <;> omega
  have h_9_11 : d 9 11%2=(potential d 9+potential d 11)%2 := by
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12 h_8_11 h_8_12 h_1_3 h_5_7
    simp [potential] <;> omega
  have h_4_13 : d 4 13%2=(potential d 4+potential d 13)%2 := by
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12 h_8_11 h_8_12 h_1_3 h_5_7 h_9_11
    simp [potential] <;> omega
  have h_1_7 : d 1 7%2=(potential d 1+potential d 7)%2 := by
    have hf:=hF 1 3 7 (by decide)
    have h1 := h_1_3
    have h2 := h_3_7
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12 h_8_11 h_8_12 h_1_3 h_5_7 h_9_11 h_4_13
    simp [potential] at h1 h2 ⊢
    omega
  have h_1_11 : d 1 11%2=(potential d 1+potential d 11)%2 := by
    have hf:=hF 1 3 11 (by decide)
    have h1 := h_1_3
    have h2 := h_3_11
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12 h_8_11 h_8_12 h_1_3 h_5_7 h_9_11 h_4_13 h_1_7
    simp [potential] at h1 h2 ⊢
    omega
  have h_1_5 : d 1 5%2=(potential d 1+potential d 5)%2 := by
    have hf:=hF 1 5 7 (by decide)
    have h1 := h_1_7
    have h2 := h_5_7
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12 h_8_11 h_8_12 h_1_3 h_5_7 h_9_11 h_4_13 h_1_7 h_1_11
    simp [potential] at h1 h2 ⊢
    omega
  have h_1_9 : d 1 9%2=(potential d 1+potential d 9)%2 := by
    have hf:=hF 1 9 11 (by decide)
    have h1 := h_1_11
    have h2 := h_9_11
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12 h_8_11 h_8_12 h_1_3 h_5_7 h_9_11 h_4_13 h_1_7 h_1_11 h_1_5
    simp [potential] at h1 h2 ⊢
    omega
  have h_4_5 : d 4 5%2=(potential d 4+potential d 5)%2 := by
    have hf:=hF 4 5 7 (by decide)
    have h1 := h_4_7
    have h2 := h_5_7
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12 h_8_11 h_8_12 h_1_3 h_5_7 h_9_11 h_4_13 h_1_7 h_1_11 h_1_5 h_1_9
    simp [potential] at h1 h2 ⊢
    omega
  have h_5_13 : d 5 13%2=(potential d 5+potential d 13)%2 := by
    have hf:=hF 4 5 13 (by decide)
    have h1 := h_4_5
    have h2 := h_4_13
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12 h_8_11 h_8_12 h_1_3 h_5_7 h_9_11 h_4_13 h_1_7 h_1_11 h_1_5 h_1_9 h_4_5
    simp [potential] at h1 h2 ⊢
    omega
  have h_1_13 : d 1 13%2=(potential d 1+potential d 13)%2 := by
    have hf:=hF 1 5 13 (by decide)
    have h1 := h_1_5
    have h2 := h_5_13
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12 h_8_11 h_8_12 h_1_3 h_5_7 h_9_11 h_4_13 h_1_7 h_1_11 h_1_5 h_1_9 h_4_5 h_5_13
    simp [potential] at h1 h2 ⊢
    omega
  have h_9_13 : d 9 13%2=(potential d 9+potential d 13)%2 := by
    have hf:=hF 1 9 13 (by decide)
    have h1 := h_1_9
    have h2 := h_1_13
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12 h_8_11 h_8_12 h_1_3 h_5_7 h_9_11 h_4_13 h_1_7 h_1_11 h_1_5 h_1_9 h_4_5 h_5_13 h_1_13
    simp [potential] at h1 h2 ⊢
    omega
  have h_12_13 : d 12 13%2=(potential d 12+potential d 13)%2 := by
    have hf:=hF 4 12 13 (by decide)
    have h1 := h_4_12
    have h2 := h_4_13
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12 h_8_11 h_8_12 h_1_3 h_5_7 h_9_11 h_4_13 h_1_7 h_1_11 h_1_5 h_1_9 h_4_5 h_5_13 h_1_13 h_9_13
    simp [potential] at h1 h2 ⊢
    omega
  have h_8_9 : d 8 9%2=(potential d 8+potential d 9)%2 := by
    have hf:=hF 8 9 11 (by decide)
    have h1 := h_8_11
    have h2 := h_9_11
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12 h_8_11 h_8_12 h_1_3 h_5_7 h_9_11 h_4_13 h_1_7 h_1_11 h_1_5 h_1_9 h_4_5 h_5_13 h_1_13 h_9_13 h_12_13
    simp [potential] at h1 h2 ⊢
    omega
  have h_8_13 : d 8 13%2=(potential d 8+potential d 13)%2 := by
    have hf:=hF 8 9 13 (by decide)
    have h1 := h_8_9
    have h2 := h_9_13
    clear hF hB h_3_7 h_3_11 h_4_7 h_4_12 h_8_11 h_8_12 h_1_3 h_5_7 h_9_11 h_4_13 h_1_7 h_1_11 h_1_5 h_1_9 h_4_5 h_5_13 h_1_13 h_9_13 h_12_13 h_8_9
    simp [potential] at h1 h2 ⊢
    omega
  intro e he
  simp only [halfEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with he0|he1|he2|he3|he4|he5|he6|he7|he8|he9|he10|he11|he12|he13|he14|he15|he16|he17|he18|he19|he20
  · rw [he0]; exact h_1_3
  · rw [he1]; exact h_1_5
  · rw [he2]; exact h_1_7
  · rw [he3]; exact h_1_9
  · rw [he4]; exact h_1_11
  · rw [he5]; exact h_1_13
  · rw [he6]; exact h_3_7
  · rw [he7]; exact h_3_11
  · rw [he8]; exact h_4_5
  · rw [he9]; exact h_4_7
  · rw [he10]; exact h_4_12
  · rw [he11]; exact h_4_13
  · rw [he12]; exact h_5_7
  · rw [he13]; exact h_5_13
  · rw [he14]; exact h_8_9
  · rw [he15]; exact h_8_11
  · rw [he16]; exact h_8_12
  · rw [he17]; exact h_8_13
  · rw [he18]; exact h_9_11
  · rw [he19]; exact h_9_13
  · rw [he20]; exact h_12_13
/-- Doubled half-integer labels: a genuine SU(2) coupling exists
exactly through the triangle and parity restrictions. -/
def Couple (a b k : Nat) : Prop :=
  a≤b+k ∧ b≤a+k ∧ k≤a+b ∧ (a+b+k)%2=0

/-- With the actual side low labels m,n, a common large radial
spin R plus the two actual parity bits carries EVERY m⊗n recoupling
channel. No side tag rank is lost at this shared datum. -/
theorem full_side_coupling (m n k R p q : Nat)
    (hp:p≤1) (hq:q≤1) (hpar:(p+q)%2=(m+n)%2)
    (hR:m+n≤2*R) (hk:Couple m n k) :
    Couple (2*R+p) (2*R+q) k := by
  unfold Couple at *
  obtain ⟨h1,h2,h3,h4⟩:=hk
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  · omega

/-- The intersection of the two genuine pair-coupling intervals
is exactly the whole external pair interval under the high-radial
routing hypotheses. -/
theorem complete_side_channel_equivalence (m n k R p q : Nat)
    (hp:p≤1) (hq:q≤1) (hpar:(p+q)%2=(m+n)%2)
    (hR:m+n≤2*R) :
    (Couple m n k ∧ Couple (2*R+p) (2*R+q) k) ↔ Couple m n k := by
  constructor
  · exact And.left
  · intro h
    exact ⟨h,full_side_coupling m n k R p q hp hq hpar hR h⟩

#print axioms half_relative_parity
#print axioms full_side_coupling
#print axioms complete_side_channel_equivalence
end LQG.SpinFoam.HalfGaussRouting
