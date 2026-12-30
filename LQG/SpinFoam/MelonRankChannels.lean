import LQG.SpinFoam.IntertwinerRankArithmetic
import LQG.SpinFoam.MelonIntegerParity

/-! The four sewn invariant channel dimensions of the true two-vertex
K4 self-energy incidence. A fixed exterior spin bounds each dimension
by its own d=2j+1 regardless of the three varying internal labels.
At zero external spins each dimension is exactly zero or one and the
allowed six labels, after exchanging complementary edges, satisfy the
four face-triangle rules of an ordinary tetrahedron. This is a
kinematic support result, not an estimate of a dynamical EPRL
coefficient or assertion of Euclidean realizability. -/
namespace LQG.SpinFoam.BulkParity
open ChannelArithmetic

def r0 (b : ExteriorLabels) (n : Labels) :=
  rank n.l01 n.l02 n.l03 b.b0
def r1 (b : ExteriorLabels) (n : Labels) :=
  rank n.l01 n.l12 n.l13 b.b1
def r2 (b : ExteriorLabels) (n : Labels) :=
  rank n.l02 n.l12 n.l23 b.b2
def r3 (b : ExteriorLabels) (n : Labels) :=
  rank n.l03 n.l13 n.l23 b.b3

def sewnRank (b : ExteriorLabels) (n : Labels) : Nat :=
  r0 b n * r1 b n * r2 b n * r3 b n

def exteriorCap (b : ExteriorLabels) : Nat := (b.b0+1)*(b.b1+1)*(b.b2+1)*(b.b3+1)

theorem sewn_rank_bound (b : ExteriorLabels) (n : Labels) :
    sewnRank b n ≤ exteriorCap b := by
  unfold sewnRank exteriorCap
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (rank_le_upper ..) (rank_le_upper ..)) (rank_le_upper ..)) (rank_le_upper ..)

theorem tight_rank_bound_iff (b : ExteriorLabels) (n : Labels) :
    sewnRank b n = exteriorCap b ↔
      r0 b n=b.b0+1 ∧ r1 b n=b.b1+1 ∧ r2 b n=b.b2+1 ∧ r3 b n=b.b3+1 := by
  constructor
  · intro H
    have h0 : r0 b n ≤ b.b0+1 := rank_le_upper ..
    have h1 : r1 b n ≤ b.b1+1 := rank_le_upper ..
    have h2 : r2 b n ≤ b.b2+1 := rank_le_upper ..
    have h3 : r3 b n ≤ b.b3+1 := rank_le_upper ..
    have C0 : 0 < b.b0+1 := Nat.zero_lt_succ _
    have C1 : 0 < b.b1+1 := Nat.zero_lt_succ _
    have C2 : 0 < b.b2+1 := Nat.zero_lt_succ _
    have C3 : 0 < b.b3+1 := Nat.zero_lt_succ _
    have first : r0 b n = b.b0+1 := by
      by_cases hn : r0 b n = b.b0+1
      · exact hn
      · exfalso
        have hx : r0 b n < b.b0+1 := by omega
        have H' : sewnRank b n ≤ ((r0 b n*(b.b1+1))*(b.b2+1))*(b.b3+1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) h1) h2) h3
        have L : ((r0 b n*(b.b1+1))*(b.b2+1))*(b.b3+1) < exteriorCap b :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hx C1) C2) C3
        omega
    have second : r1 b n = b.b1+1 := by
      by_cases hn : r1 b n = b.b1+1
      · exact hn
      · exfalso
        have hx : r1 b n < b.b1+1 := by omega
        have H' : sewnRank b n ≤ ((b.b0+1)*r1 b n*(b.b2+1))*(b.b3+1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (Nat.le_refl _)) h2) h3
        have L : ((b.b0+1)*r1 b n*(b.b2+1))*(b.b3+1) < exteriorCap b :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hx C0) C2) C3
        omega
    have third : r2 b n = b.b2+1 := by
      by_cases hn : r2 b n = b.b2+1
      · exact hn
      · exfalso
        have hx : r2 b n < b.b2+1 := by omega
        have H' : sewnRank b n ≤ (b.b0+1)*(b.b1+1)*r2 b n*(b.b3+1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) (Nat.le_refl _)) h3
        have L : (b.b0+1)*(b.b1+1)*r2 b n*(b.b3+1) < exteriorCap b :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hx (Nat.mul_pos C0 C1)) C3
        omega
    have fourth : r3 b n = b.b3+1 := by
      by_cases hn : r3 b n = b.b3+1
      · exact hn
      · exfalso
        have hx : r3 b n < b.b3+1 := by omega
        have H' : sewnRank b n ≤ (b.b0+1)*(b.b1+1)*(b.b2+1)*r3 b n :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) (Nat.le_refl _)
        have L : (b.b0+1)*(b.b1+1)*(b.b2+1)*r3 b n < exteriorCap b :=
          Nat.mul_lt_mul_of_pos_left hx (Nat.mul_pos (Nat.mul_pos C0 C1) C2)
        omega
    exact ⟨first,second,third,fourth⟩
  · rintro ⟨h0,h1,h2,h3⟩
    simp [sewnRank,exteriorCap,h0,h1,h2,h3]

def triple (a b c : Nat) : Prop :=
  (a+b+c)%2=0 ∧ a≤b+c ∧ b≤a+c ∧ c≤a+b
instance (a b c : Nat) : Decidable (triple a b c) := by unfold triple;infer_instance

def starTriples (n : Labels) : Prop :=
  triple n.l01 n.l02 n.l03 ∧ triple n.l01 n.l12 n.l13 ∧
  triple n.l02 n.l12 n.l23 ∧ triple n.l03 n.l13 n.l23

def faceTriples (n : Labels) : Prop :=
  triple n.l12 n.l13 n.l23 ∧ triple n.l02 n.l03 n.l23 ∧
  triple n.l01 n.l03 n.l13 ∧ triple n.l01 n.l02 n.l12

def opposite (n : Labels) : Labels :=
  ⟨n.l23,n.l13,n.l12,n.l03,n.l02,n.l01⟩

theorem opposite_involution (n : Labels) : opposite (opposite n)=n := by cases n;rfl

theorem triple_rev (a b c : Nat) : triple a b c ↔ triple c b a := by unfold triple;omega

theorem star_face_dual (n : Labels) : starTriples n ↔ faceTriples (opposite n) := by
  unfold starTriples faceTriples opposite
  simp only [←triple_rev n.l01 n.l02 n.l03,
    ←triple_rev n.l01 n.l12 n.l13,
    ←triple_rev n.l02 n.l12 n.l23,
    ←triple_rev n.l03 n.l13 n.l23]

def vacuumBoundary : ExteriorLabels := ⟨0,0,0,0⟩

instance (n : Labels) : Decidable (starTriples n) := by unfold starTriples;infer_instance

theorem vacuum_rank (n : Labels) :
    sewnRank vacuumBoundary n = if starTriples n then 1 else 0 := by
  unfold sewnRank vacuumBoundary r0 r1 r2 r3 starTriples
  have rk (a b c : Nat) : rank a b c 0 = if triple a b c then 1 else 0 := vacuum_leg a b c
  simp only [rk]
  by_cases h0 : triple n.l01 n.l02 n.l03 <;>
    by_cases h1 : triple n.l01 n.l12 n.l13 <;>
    by_cases h2 : triple n.l02 n.l12 n.l23 <;>
    by_cases h3 : triple n.l03 n.l13 n.l23 <;> simp [h0,h1,h2,h3]

theorem vacuum_face_support (n : Labels) :
    sewnRank vacuumBoundary n = 1 ↔ faceTriples (opposite n) := by
  rw [←star_face_dual,vacuum_rank]
  by_cases h : starTriples n <;> simp [h]

#print axioms sewn_rank_bound
#print axioms tight_rank_bound_iff
#print axioms star_face_dual
#print axioms vacuum_face_support
end LQG.SpinFoam.BulkParity
