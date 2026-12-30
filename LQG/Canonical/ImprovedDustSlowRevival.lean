import Std

namespace LQG.Canonical.ImprovedDustSlowRevival

def prefixSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => prefixSum f n + f n

/-- The high-mode regular part of the rank-one secular equation is
an actual sliding telescoping tail, here before inserting f(k)=1/(k+1). -/
theorem slidingTail (f : Nat → Rat) (m N : Nat) :
    prefixSum (fun j => f (m+j)-f j) N =
    prefixSum f (m+N)-prefixSum f m-prefixSum f N := by
  induction N with
  | zero => simp [prefixSum] <;> grind
  | succ n ih =>
    simp only [Nat.add_succ, prefixSum, ih]
    grind

def alt : List Int → Int
  | [] => 0
  | x::xs => x-alt xs

/-- One Pascal expansion from its previous coefficient p. If an
input row starts with one, the new row after dropping its first
one is exactly edge 1 applied to the remaining old coefficients. -/
def edge (p : Int) : List Int → List Int
  | [] => [p]
  | x::xs => (p+x)::edge x xs

theorem altEdge (p : Int) (xs : List Int) : alt (edge p xs)=p := by
  induction xs generalizing p with
  | nil => simp [edge, alt]
  | cons a xs ih =>
    simp only [edge, alt, ih]
    grind

/-- The Laplace integral of every L_n^(1) is the alternating
sum of the nonconstant portion of the next Pascal row after
termwise factorial cancellation. Its amplitude is exactly one. -/
theorem laguerreLaplaceNumerator (tail : List Int) :
    alt (edge 1 tail)=1 := altEdge 1 tail

/-- The regular part excludes k=m; the two low-mode terms are
H_(m-1) each, and the infinite upper telescoping tail is -H_m. -/
theorem secularConstant (hBelow hAt invM : Rat) (h : hAt=hBelow+invM) :
    invM+(2*hBelow-hAt)=hBelow := by grind

/-- Difference of C_2 and C_1 and the number of log² cycles needed
for a phase of exactly half a revolution in the first two even bulk modes. -/
theorem twoModeBeat :
    (1+(1:Rat)/4)-(1:Rat)/2=3/4 ∧
    (2:Rat)/3*(3/4)=1/2 := by decide +kernel

/-- For f0+s f1 versus f0-s f1, the signed difference of physical
bin probabilities comes entirely from their coherent overlap. -/
theorem binContrast (a b : Rat) :
    (a+b)^2-(a-b)^2=4*a*b := by grind

/-- At Y=2 the primitive Y² exp(-Y) gives the exact factor four;
the polynomial identity is the integration-by-parts jet behind it. -/
theorem overlapDerivative (Y : Rat) : 2*Y-Y^2=Y*(2-Y) := by grind

end LQG.Canonical.ImprovedDustSlowRevival
