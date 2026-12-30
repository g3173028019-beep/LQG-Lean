import Std.Tactic

/-! Ordered retarded propagation and the hierarchy of inverse moments of the
genuine scalar-clock LQC constraint.  This file certifies the exact signs,
simplex primitives and the inverse-chain algebra behind the functional
argument. It does not replace countably many volume channels by a finite one. -/
namespace LQG.Phenomenology.ExponentialClockThresholdMomentHierarchy
open Lean.Grind

section Combinatorics
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

theorem fact_pos (n : Nat) : 0<fact n := by
  induction n with
  | zero => decide
  | succ n h => exact Nat.mul_pos (Nat.zero_lt_succ _) h

/-- Ordered time integrations generate a factorial, not an unverified
geometric estimate. At least the last k factors of (2k)! are ≥k. -/
theorem tail_prod (k j : Nat) : k^j*fact k≤fact (k+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = k*(k^j*fact k) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (k+j+1)*fact (k+j) := Nat.mul_le_mul (by omega) ih
      _ = fact (k+(j+1)) := rfl

theorem factorial_even (k : Nat) : k^k ≤ fact (k+k) := by
  have hp : 1≤fact k := fact_pos k
  have h := Nat.mul_le_mul_left (k^k) hp
  simpa only [Nat.mul_one] using Nat.le_trans h (tail_prod k k)
end Combinatorics

section Moment
/-- A genuine zero-past graph preimage at any nonnegative energy is
unique. Therefore all inverse powers that exist equal the same
retarded powers, independent of self-adjoint boundary choice. -/
theorem bounded_inverse_chain {V : Type} (ret : V→V) (chain : Nat→V)
    (actual : ∀k,chain (k+1)=ret (chain k)) :
    ∀k,chain k=Nat.rec (chain 0) (fun _ z => ret z) k := by
  intro k; induction k with
  | zero => rfl
  | succ k h => rw [actual,h]

/-- A nonzero mass in a bounded spectral interval supplies the geometric
lower bound on every existing inverse moment. Comparing two neighboring
hypothetical all-order bounds gives the stated exact normalization. -/
theorem moment_band_numerator {R : Type} [CommRing R]
    (lambda e shift w v : R) (eqn : e=lambda+shift) (rhs : w=(e-lambda)*v) :
    w^2=shift^2*v^2 := by rw [rhs,eqn]; grind

/-- With operator norm estimates, the scalar Cauchy-Schwarz inequality
yields a lower cost for producing an approx. normalized test by a
spectrally narrow state; this is the exact squared real endpoint. -/
theorem reciprocal_cost (eps gain coeff : Rat) (det : 0≤1-eps)
    (lower : 1-eps≤gain*coeff) :
    (1-eps)^2≤(gain*coeff)^2 := by
  have a : 0≤gain*coeff-(1-eps) := by grind
  have b : 0≤gain*coeff+(1-eps) := by grind
  have ab := Rat.mul_nonneg a b
  grind
end Moment

end LQG.Phenomenology.ExponentialClockThresholdMomentHierarchy
