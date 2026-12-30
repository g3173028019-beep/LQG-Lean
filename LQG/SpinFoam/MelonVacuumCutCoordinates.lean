import LQG.SpinFoam.MelonRankChannels

/-! Integer cut coordinates for the genuine vacuum-exterior K4
self-energy label support. Exchange complementary edges as in
MelonRankChannels to get tetrahedral face distances. Every such
nonnegative triangular parity-admissible six-tuple is the sum of four
singleton cut metrics and three 2+2 cut metrics, all with integer
nonnegative weights, uniquely after setting the smallest 2+2 weight
to zero. No automatic Euclidean or Lorentzian metric-simplex
realization follows; these are the exact kinematic spin labels. -/
namespace LQG.SpinFoam.BulkParity

structure CutCoordinates where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  b01 : Nat
  b02 : Nat
  b03 : Nat
  deriving DecidableEq, Repr

def normalized (c : CutCoordinates) : Prop := c.b01=0 ∨ c.b02=0 ∨ c.b03=0

def cutEncode (c : CutCoordinates) : Labels :=
  ⟨c.a0+c.a1+c.b02+c.b03,
   c.a0+c.a2+c.b01+c.b03,
   c.a0+c.a3+c.b01+c.b02,
   c.a1+c.a2+c.b01+c.b02,
   c.a1+c.a3+c.b01+c.b03,
   c.a2+c.a3+c.b02+c.b03⟩

theorem cut_triangular (c : CutCoordinates) : faceTriples (cutEncode c) := by
  unfold faceTriples triple cutEncode
  dsimp only
  omega

def s01 (n : Labels) := n.l01+n.l23
def s02 (n : Labels) := n.l02+n.l13
def s03 (n : Labels) := n.l03+n.l12
def maxPair (n : Labels) := max (s01 n) (max (s02 n) (s03 n))

def split01 (n : Labels) := (maxPair n - s01 n)/2
def split02 (n : Labels) := (maxPair n - s02 n)/2
def split03 (n : Labels) := (maxPair n - s03 n)/2

def cutDecode (n : Labels) : CutCoordinates :=
  ⟨(n.l01+n.l02-n.l12)/2 - split03 n,
   (n.l01+n.l12-n.l02)/2 - split02 n,
   (n.l02+n.l12-n.l01)/2 - split01 n,
   (n.l03+n.l13-n.l01)/2 - split01 n,
   split01 n,split02 n,split03 n⟩

theorem decode_normalized (n : Labels) : normalized (cutDecode n) := by
  unfold normalized cutDecode split01 split02 split03 maxPair
  dsimp only
  omega

theorem opposite_sum_parities (n : Labels) (h : faceTriples n) :
    s01 n%2=s02 n%2 ∧ s02 n%2=s03 n%2 := by
  unfold faceTriples triple at h
  unfold s01 s02 s03
  omega

theorem recover_distance_labels (n : Labels) (h : faceTriples n) :
    cutEncode (cutDecode n) = n := by
  cases n with
  | mk x y z u v w =>
    unfold faceTriples triple at h
    dsimp only at h
    simp only [cutEncode,cutDecode,split01,split02,split03,maxPair,s01,s02,s03]
    by_cases h01 : y+v ≤ x+w ∧ z+u ≤ x+w
    · have M : max (x+w) (max (y+v) (z+u))=x+w := by omega
      rw [M]; congr 1 <;> omega
    · by_cases h02 : x+w ≤ y+v ∧ z+u ≤ y+v
      · have M : max (x+w) (max (y+v) (z+u))=y+v := by omega
        rw [M]; clear h01 M; congr 1 <;> omega
      · have h03 : x+w ≤ z+u ∧ y+v ≤ z+u := by omega
        have M : max (x+w) (max (y+v) (z+u))=z+u := by omega
        rw [M]; clear h01 h02 M; congr 1 <;> omega

theorem recover_cut_coordinates (c : CutCoordinates)(h : normalized c) :
    cutDecode (cutEncode c)=c := by
  cases c with
  | mk a0 a1 a2 a3 b01 b02 b03 =>
    unfold normalized at h
    dsimp only at h
    simp only [cutDecode,cutEncode,split01,split02,split03,maxPair,s01,s02,s03]
    rcases h with h|h|h
    · have S1 : a0+a1+b02+b03+(a2+a3+b02+b03) = a0+a1+a2+a3+2*b02+2*b03 := by omega
      have S2 : a0+a2+b01+b03+(a1+a3+b01+b03) = a0+a1+a2+a3+2*b01+2*b03 := by omega
      have S3 : a0+a3+b01+b02+(a1+a2+b01+b02) = a0+a1+a2+a3+2*b01+2*b02 := by omega
      rw [S1,S2,S3,show max (a0+a1+a2+a3+2*b02+2*b03)
        (max (a0+a1+a2+a3+2*b01+2*b03) (a0+a1+a2+a3+2*b01+2*b02)) =
        a0+a1+a2+a3+2*b02+2*b03 by omega]
      congr 1 <;> omega
    · have S1 : a0+a1+b02+b03+(a2+a3+b02+b03) = a0+a1+a2+a3+2*b02+2*b03 := by omega
      have S2 : a0+a2+b01+b03+(a1+a3+b01+b03) = a0+a1+a2+a3+2*b01+2*b03 := by omega
      have S3 : a0+a3+b01+b02+(a1+a2+b01+b02) = a0+a1+a2+a3+2*b01+2*b02 := by omega
      rw [S1,S2,S3,show max (a0+a1+a2+a3+2*b02+2*b03)
        (max (a0+a1+a2+a3+2*b01+2*b03) (a0+a1+a2+a3+2*b01+2*b02)) =
        a0+a1+a2+a3+2*b01+2*b03 by omega]
      congr 1 <;> omega
    · have S1 : a0+a1+b02+b03+(a2+a3+b02+b03) = a0+a1+a2+a3+2*b02+2*b03 := by omega
      have S2 : a0+a2+b01+b03+(a1+a3+b01+b03) = a0+a1+a2+a3+2*b01+2*b03 := by omega
      have S3 : a0+a3+b01+b02+(a1+a2+b01+b02) = a0+a1+a2+a3+2*b01+2*b02 := by omega
      rw [S1,S2,S3,show max (a0+a1+a2+a3+2*b02+2*b03)
        (max (a0+a1+a2+a3+2*b01+2*b03) (a0+a1+a2+a3+2*b01+2*b02)) =
        a0+a1+a2+a3+2*b01+2*b02 by omega]
      congr 1 <;> omega

theorem unique_cut_coordinates (n : Labels) (h : faceTriples n) :
    ∃ c : CutCoordinates, normalized c ∧ cutEncode c=n ∧
      ∀ d : CutCoordinates, normalized d → cutEncode d=n → d=c := by
  refine ⟨cutDecode n,decode_normalized n,recover_distance_labels n h,?_⟩
  intro d hd hdn
  rw [←hdn,recover_cut_coordinates d hd]

def melonLabel (c : CutCoordinates) : Labels := opposite (cutEncode c)

theorem vacuum_rank_one (c : CutCoordinates) :
    sewnRank vacuumBoundary (melonLabel c)=1 := by
  apply (vacuum_face_support _).mpr
  rw [melonLabel,opposite_involution]
  exact cut_triangular c

theorem complete_vacuum_support (n : Labels) :
    sewnRank vacuumBoundary n = 1 ↔
    ∃ c : CutCoordinates, normalized c ∧ melonLabel c=n ∧
      ∀ d : CutCoordinates, normalized d → melonLabel d=n → d=c := by
  constructor
  · intro h
    have tri := (vacuum_face_support n).mp h
    obtain ⟨c,hc,he,huni⟩ := unique_cut_coordinates (opposite n) tri
    refine ⟨c,hc,by rw [melonLabel,he,opposite_involution],?_⟩
    intro d hd hdn
    apply huni d hd
    rw [←hdn,melonLabel,opposite_involution]
  · rintro ⟨c,_,rfl,_⟩
    exact vacuum_rank_one c

#print axioms cut_triangular
#print axioms recover_distance_labels
#print axioms recover_cut_coordinates
#print axioms complete_vacuum_support
end LQG.SpinFoam.BulkParity
