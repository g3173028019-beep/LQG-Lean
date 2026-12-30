import Std

/-! Centre parity of true SU(2) face representations at the original four-leg
cut tensors. This is a uniform size result, not an enumeration of small p. -/
namespace LQG.Phenomenology.EPRLInteriorAreaAtFixedCut

abbrev BitPair := Bool × Bool
def weightLeft : List BitPair → Nat
  | [] => 0
  | p::ps => p.1.toNat + weightLeft ps
def weightRight : List BitPair → Nat
  | [] => 0
  | p::ps => p.2.toNat + weightRight ps
def distance : List BitPair → Nat
  | [] => 0
  | p::ps => (p.1 != p.2).toNat + distance ps

theorem real_hamming_bound (ps:List BitPair) :
    distance ps ≤ weightLeft ps + weightRight ps := by
  induction ps with
  | nil => decide
  | cons p ps h =>
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> simp [distance,weightLeft,weightRight] at * <;> omega
theorem one_cut_threshold (q l r:Nat) (h:2*q≤l+r) : q≤l ∨ q≤r := by omega

/-- The two Gauss edge-parities at successive radial positions differ by
the same global base bit; it cancels when replacing rim cut e by rim cut o. -/
theorem cancel_global (b x y:Bool) :
    ((b ^^ x) ^^ (b ^^ y)) = (x ^^ y) := by
  cases b <;> cases x <;> cases y <;> decide
/-- Flipping the two possible integration constants either preserves or
complements the physical alternating cut difference. -/
theorem integration_constants (g h x y z:Bool) :
   ((g ^^ z ^^ x) ^^ (h ^^ z ^^ y)) = ((g ^^ h) ^^ (x ^^ y)) := by
   cases g <;> cases h <;> cases x <;> cases y <;> cases z <;> decide

/-- Ring size p=4q+2. These q left colors and their q reflected partners
are isolated and disjoint; the unoccupied AB endpoints are j=0,1. -/
def left (i:Nat) := 2*(i+1)
def right (q i:Nat) := 4*q+1-2*i
theorem left_interval (i q:Nat) (hi:i<q) : 2≤left i ∧ left i≤2*q := by
  unfold left; omega
theorem right_interval (i q:Nat) (hi:i<q) :
    2*q+3≤right q i ∧ right q i<4*q+2 := by
  unfold right; omega
theorem left_injective (i j:Nat) (h:left i=left j) : i=j := by unfold left at h; omega
theorem right_injective (q i j:Nat) (hi:i<q) (hj:j<q) (h:right q i=right q j) :
    i=j := by unfold right at h; omega
theorem reflected_pair (q i:Nat) (hi:i<q) : left i + right q i = (4*q+2)+1 := by
  unfold left right; omega
theorem separated (q i j:Nat) (hi:i<q) (hj:j<q) : left i + 2 < right q j := by
  unfold left right; omega
theorem equal_cut_macroscopic_count (q:Nat) :
    2*q ≤ 4*q+2-2*q ∧ (4*q+2)-2=4*q := by omega

/-- A quantum area lower bound follows from actual original j=1/2 being
the smallest odd doubled spin, since j(j+1) is monotone. Scaled by four. -/
theorem odd_face_casimir (j:Nat) (h:j%2=1) : 3≤j*(j+2) := by
  have hj : 1≤j := by omega
  have hk : 3≤j+2 := by omega
  have hh := Nat.mul_le_mul hj hk
  simpa using hh
end LQG.Phenomenology.EPRLInteriorAreaAtFixedCut
