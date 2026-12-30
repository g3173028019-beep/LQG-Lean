import LQG.Kinematics.KSQSDRawScalarTerminalMoment

/-! The same genuine extreme coefficient appears at each possible
volume insertion in an iterated H commutator. The sign of the finite
difference is proved analytically from the real square root; its
nonzero derivative prefactor and exact word factorizations are here. -/
namespace LQG.Kinematics.KSQSDUnconfinedClockJets
open Lean.Grind

section Weights
variable {F : Type} [Field F]

def frontProd (w : Nat→F) : Nat→Nat→F
  | 0, _ => 1
  | n+1, i => w i*frontProd w n (i+1)

theorem backProd (w : Nat→F) (n i : Nat) :
    frontProd w (n+1) i=frontProd w n i*w (i+n) := by
  induction n generalizing i with
  | zero => simp [frontProd]; grind
  | succ n ih =>
    change w i*frontProd w (n+1) (i+1)
      = (w i*frontProd w n (i+1))*w (i+(n+1))
    rw [ih]
    have h : i+1+n=i+(n+1) := by omega
    rw [h, Semiring.mul_assoc]

def signedDiff (f : Nat→F) : Nat→Nat→F
  | 0, i => f i
  | k+1, i => signedDiff f k i-signedDiff f k (i+1)

def extremeAd (w f : Nat→F) : Nat→Nat→F
  | 0, i => f i
  | k+1, i => w (i+k)*extremeAd w f k i - w i*extremeAd w f k (i+1)

/-- The leading extreme coefficient of ad_H^k(V) is the product
of all true upper transfer weights times just one kth finite difference. -/
theorem insertion_factorization (w f : Nat→F) (k i : Nat) :
    extremeAd w f k i=frontProd w k i*signedDiff f k i := by
  induction k generalizing i with
  | zero => simp [extremeAd,frontProd,signedDiff]; grind
  | succ k ih =>
    simp only [extremeAd,signedDiff,ih]
    have h1:=backProd w k i
    have h2 : frontProd w (k+1) i=w i*frontProd w k (i+1) := rfl
    grind
end Weights

def nLowering : List Bool→Int
  | [] => 0
  | b::ss => (if b then 0 else 1)+nLowering ss

def charge : List Bool→Int
  | [] => 0
  | b::ss => (if b then 2 else -4)+charge ss

theorem top_charge (ss : List Bool) :
    charge ss=2*(ss.length:Int)-6*nLowering ss := by
  induction ss with
  | nil => decide +kernel
  | cons b s ih => cases b <;> simp [charge, nLowering, ih] <;> omega

def derivativeFactor : Nat→Rat
  | 0 => 1
  | k+1 => derivativeFactor k*(1/2-(k:Rat))

theorem half_not_nat (k : Nat) : (1/2:Rat)≠(k:Rat) := by
  cases k with
  | zero => decide +kernel
  | succ k =>
    have nn : (0:Rat)≤(k:Rat) := by exact OrderedRing.natCast_nonneg
    have hh : (1/2:Rat)<1 := by decide +kernel
    have hs : (1:Rat)≤(k:Rat)+1 := by grind
    simp only [Semiring.natCast_succ]
    grind

theorem nonzero_sqrt_derivative (k : Nat) : derivativeFactor k≠0 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have h:=half_not_nat k
    simp only [derivativeFactor]
    grind

#print axioms insertion_factorization
#print axioms nonzero_sqrt_derivative
end LQG.Kinematics.KSQSDUnconfinedClockJets
