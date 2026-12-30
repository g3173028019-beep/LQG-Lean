import LQG.Kinematics.KSQSDBareClockThreshold

/-! Finite spectral bin and ordered-power estimates for the actual
high-volume near-zero ordinary-H Weyl construction. The genuine
magnetic regularity and physical source domain are in the accompanying
analytic note. -/
namespace LQG.Kinematics.KSQSDHighVolumeWeyl
open Lean.Grind

def mass : List Rat → Rat
  | [] => 0
  | x::l => x+mass l

def sqmass : List Rat → Rat
  | [] => 0
  | x::l => x*x+sqmass l

def distanceCost (a : Rat) : List Rat → Rat
  | [] => 0
  | x::l => (a-x)*(a-x)+distanceCost a l

theorem cost_expand (a : Rat) (l : List Rat) :
    distanceCost a l=(l.length:Rat)*a*a-2*a*mass l+sqmass l := by
  induction l with
  | nil => simp [distanceCost,mass,sqmass]; grind
  | cons x l ih =>
    simp only [distanceCost,mass,sqmass,List.length_cons]
    have hlen : ((l.length+1:Nat):Rat)=(l.length:Rat)+1 := by simp
    rw [hlen,ih]
    grind

theorem cost_nonnegative (a : Rat) (l : List Rat) : 0≤distanceCost a l := by
  induction l with
  | nil => simp [distanceCost]
  | cons x l ih =>
    have h := OrderedRing.sq_nonneg (a:=a-x)
    simp only [distanceCost]
    grind

/-- Identical independent spectral samples have at least inverse
bin-count probability of lying together in one common bin. -/
theorem diagonal_mass (l : List Rat) :
    (mass l)^2 ≤ (l.length:Rat)*sqmass l := by
  induction l with
  | nil => simp [mass,sqmass]; grind
  | cons x l ih =>
    have p := cost_nonnegative x l
    rw [cost_expand] at p
    simp only [mass,sqmass,List.length_cons]
    have hlen : ((l.length+1:Nat):Rat)=(l.length:Rat)+1 := by simp
    rw [hlen]
    grind

theorem normalized_diagonal (l : List Rat) (h : mass l=1) :
    1≤(l.length:Rat)*sqmass l := by
  have d:=diagonal_mass l
  rw [h] at d
  grind

section Ordered
variable {R : Type} [Ring R]

def ad (A B : R) : R := A*B-B*A

/-- Repeated commutation through a power introduces only lower
source powers; this is the exact recursion behind the graph and
intrinsic signed-cubic guards. -/
def strip (A B : R) : Nat → R
  | 0 => 0
  | n+1 => A^n*ad A B+strip A B n*A

theorem strip_exact (A B : R) (n : Nat) :
    strip A B n=ad (A^n) B := by
  induction n with
  | zero => simp [strip,ad,Semiring.pow_zero,Semiring.one_mul,Semiring.mul_one]; grind
  | succ n ih =>
    simp only [strip,ih,ad,Semiring.pow_succ]
    grind [Semiring.mul_assoc,Semiring.left_distrib,Semiring.right_distrib]

end Ordered

#print axioms normalized_diagonal
#print axioms strip_exact
end LQG.Kinematics.KSQSDHighVolumeWeyl
