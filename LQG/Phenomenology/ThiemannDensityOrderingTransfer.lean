import Std

/-! # Exact bare cosine geometry of the cross-sign inverse-volume kernel
This is the operator distinguishing signed-Θ and positive-middle
density. The negative labels are *gravitational spectral modes*, not
physical negative-frequency solutions. See tr-density-ordering-transfer.md
for the full Hilbert–Schmidt estimate. -/
namespace LQG.Phenomenology.TROrderingTransfer
open Lean.Grind

/-- Each p is one coherent real or imaginary cross-coefficient
of conj(B_n)C_n. It need not be positive. -/
structure CrossRow where
  n : Nat
  p : Rat

def omega (n : Nat) : Rat := 2*(n:Rat)

def inverseHarm (n : Nat) : Rat :=
  if n=0 then 0 else (n:Rat)⁻¹

def geometric : List CrossRow → Rat
  | [] => 0
  | a::as => omega a.n * inverseHarm a.n * a.p + geometric as

def covariance : List CrossRow → Rat
  | [] => 0
  | a::as => (if a.n=0 then 0 else a.p) + covariance as

/-- In particular one may use any constant representatives: the zero
row is removed, not multiplied by a spurious finite covariance weight.
The factor two is the original cosine frequency 2n rather than n. -/
theorem inverse_volume_covariance (as : List CrossRow) :
    geometric as = 2*covariance as := by
  induction as with
  | nil => simp [geometric,covariance]
  | cons a as ih =>
    by_cases hn:a.n=0
    · simp [geometric,covariance,hn,inverseHarm,ih,omega] <;> grind
    · have hq : (a.n:Rat) ≠ 0 := by exact_mod_cast hn
      have hi:=Rat.mul_inv_cancel _ hq
      simp [geometric,covariance,omega,inverseHarm,hn]
      grind

section Energy
variable {R : Type} [Field R]

/-- Two integrations of either mixed cosh/cos or decaying/oscillatory
angular product divide by (k ± iν)², never by (k−ν)². In particular,
there is no resonance singularity along k=ν. -/
theorem mixed_transfer_denominator (k nu x y A B : R)
   (realPart : A=(k*k-nu*nu)*x-2*k*nu*y)
   (imagPart : B=2*k*nu*x+(k*k-nu*nu)*y) :
   A*A+B*B=(k*k+nu*nu)*(k*k+nu*nu)*(x*x+y*y) := by grind

/-- In a coherent pair of incoming profiles the transfer to a negative
gravitational level has a cross term. Dropping it would not produce
the correct positive trace-class ordering difference on superpositions. -/
theorem tower_coherence (nu a b c d : R) :
   nu*nu*((a+c)*(a+c)+(b+d)*(b+d))
   - nu*nu*(a*a+b*b) - nu*nu*(c*c+d*d)
   =2*nu*nu*(a*c+b*d) := by grind

end Energy
end LQG.Phenomenology.TROrderingTransfer
#print axioms LQG.Phenomenology.TROrderingTransfer.inverse_volume_covariance
#print axioms LQG.Phenomenology.TROrderingTransfer.mixed_transfer_denominator
#print axioms LQG.Phenomenology.TROrderingTransfer.tower_coherence
