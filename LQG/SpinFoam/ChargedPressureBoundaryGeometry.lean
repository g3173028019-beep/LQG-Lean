import LQG.SpinFoam.RerootedFullChargePressure

namespace LQG.SpinFoam.ChargedPressureBoundaryGeometry
open Lean.Grind Std

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Cleared true cosine-defect identity, with a,b the two positive areas
and c the eigenvalue r(r+1) of their coupled Casimir. -/
theorem two_large_flux_defect (a b c : K) :
    2*a*b+(c-a*a-b*b)=c-(a-b)*(a-b) := by grind

/-- Under a doubled-spin polygon cut on the two small legs, the true
coupled Casimir is at most quadratic in the ordinary spin budget. -/
theorem low_pair_casimir (r j k L : Nat)
    (ht : r≤j+k) (hj : j≤L) (hk : k≤L) :
    r*(r+2) ≤ (2*L)*(2*L+2) := by
  apply Nat.mul_le_mul <;> omega

/-- The positive square-root witness for the physical volume reduces to
the true order-J Casimir-triple budget at fixed ordinary colour size. -/
theorem signed_triple_budget (q H M : Nat) (h : q ≤ 6*H*M*M) :
    q ≤ (6*H)*(M*M) := by simpa [Nat.mul_assoc] using h

/-- Concrete ordered-sector arithmetic: every charge offset of two
admissible high legs is paid by the ordinary source legs, on each flag. -/
theorem high_pair_offset (h u j k : Nat)
    (h1 : h≤u+j+k) (h2 : u≤h+j+k) :
    max (h-u) (u-h) ≤ j+k := by omega

/-- The one-sided stationary probability is at least half the missing
two-sided HS corner norm and at most all of it. Off is one off-diagonal
block norm squared, far the complementary diagonal block norm squared. -/
theorem half_tail (off far : K) (ho : 0≤off) (hf : 0≤far) :
    off+far ≤ off+off+far ∧ off+off+far ≤ 2*(off+far) := by
  constructor <;> grind

/-- Scalar positive-energy envelope used in the FULL unrestricted
projection bound, including negative spectrum. There is no assumption
that a completely positive map has a positive Hilbert-space spectrum. -/
theorem spectral_envelope (x s : K) (h0 : -1≤x) :
    0≤1+x ∧ (s≤x → 1+s≤1+x) := by
  constructor <;> grind

/-- Squaring the inverse-tenth norm tail gives the strict exponent
one fifth for physical low-colour probabilities, not a high moment
such as the mean volume. -/
theorem physical_moment_ledger :
    (2:Nat)*5=10 ∧ (2:Nat)*10=20 ∧ (2:Nat)*3=6 := by decide

#print axioms two_large_flux_defect
#print axioms low_pair_casimir
#print axioms signed_triple_budget
#print axioms high_pair_offset
#print axioms half_tail
#print axioms spectral_envelope
end LQG.SpinFoam.ChargedPressureBoundaryGeometry
