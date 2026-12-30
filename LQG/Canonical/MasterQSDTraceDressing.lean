import Std
namespace LQG.Canonical.MasterQSDTraceDressing
def code (a b : Rat) : Nat → Rat
  | 0 => a
  | 1 => b
  | _ + 2 => 0
-- Twice half-trace on the orthonormal SU(2) characters, double-spin label n.
def twiceW (f : Nat → Rat) : Nat → Rat
  | 0 => f 1
  | n+1 => f n + f (n+2)
theorem compressed (a b : Rat) : twiceW (code a b) 0=b ∧ twiceW (code a b) 1=a ∧ twiceW (code a b) 2=b := by simp [twiceW,code] <;> grind
theorem occupiedMoments : twiceW (code 0 1) 1=0 ∧ twiceW (twiceW (code 0 1)) 1=2 := by simp [twiceW,code] <;> grind
theorem halfBound (a b : Rat) : (a^2+b^2)^2-(2*a*b)^2=(a^2-b^2)^2 := by grind
theorem notLorentz {ι : Type} (num old : ι → Nat) (v : ι) (h : num v ≤ 1) : num v ≠ old v+2 := by omega
-- Haar second moments: ± four quaternion unit basis vectors form an exact degree-two rule.
def sample (r x y z b c d u i j k : Rat) := (-8)*(r*u-x*i-y*j-z*k)*(b*i+c*j+d*k)
def sum8 (r x y z b c d : Rat) := let f := sample r x y z b c d; f 1 0 0 0 + f (-1) 0 0 0 + f 0 1 0 0 + f 0 (-1) 0 0 + f 0 0 1 0 + f 0 0 (-1) 0 + f 0 0 0 1 + f 0 0 0 (-1)
theorem translatedRow (r x y z b c d : Rat) : sum8 r x y z b c d=16*(x*b+y*c+z*d) := by unfold sum8 sample; grind
theorem traceDark (b c d : Rat) : sum8 1 0 0 0 b c d=0 := by rw [translatedRow]; grind
end LQG.Canonical.MasterQSDTraceDressing
