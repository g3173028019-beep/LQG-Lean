import Std.Tactic

/-! The full true inward volume path, in the original 1/n-weighted
coordinates, simplifies at n=1 to j(−β/4)^(j−1). The coefficient
is not an arbitrary gain fitted to the first few frequencies. -/
namespace LQG.Phenomenology.ExponentialLowestVolumeHarmonicSignal
open Lean.Grind

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def odds : Nat → Nat
  | 0 => 1
  | n+1 => (2*(n+1)+1)*odds n

def rising (j : Nat) : Nat→Nat
  | 0 => 1
  | n+1 => (j+(n+1))*rising j n

theorem fact_pos (n : Nat) : 0<fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.zero_lt_succ n) ih

theorem product_interval (j n : Nat) :
    rising j n * fact j = fact (j+n) := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising, show j+(n+1)=(j+n)+1 by omega]
    change ((j+n+1)*rising j n)*fact j = ((j+n)+1)*fact (j+n)
    rw [Nat.mul_assoc,ih]

theorem odd_even (n : Nat) :
    2^n*fact n*odds n=fact (2*n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, fact, odds,show 2*(n+1)+1=(2*n+1)+2 by omega]
    change _ = (2*n+1+2)*((2*n+1+1)*fact (2*n+1))
    rw [←ih]; grind

/-- j=n+1. The n! from the inward edges k/(j−k) has canceled.
The remaining squared-frequency detunings telescope *exactly*. -/
theorem bottom_path (n : Nat) :
    2^n*odds n = (n+1)*rising (n+1) n := by
  have a := odd_even n
  have b := product_interval (n+1) n
  rw [show n+1+n=2*n+1 by omega,←a] at b
  change rising (n+1) n*((n+1)*fact n)=_ at b
  apply Nat.eq_of_mul_eq_mul_left (fact_pos n)
  calc
    fact n*(2^n*odds n)=2^n*fact n*odds n := by grind
    _=rising (n+1) n*((n+1)*fact n) := b.symm
    _=_ := by grind

/-- Denominator-cleared normalized raw physical amplitude.  Here
t=2^(j−1), denominator=rising(j,j−1), drive=(−β)^(j−1). -/
theorem raw_coefficient (t odd denominator j amp drive : Rat)
    (pos : 0<denominator) (step : t*denominator*amp=drive*odd)
    (factored : t*odd=j*denominator) : t^2*amp=drive*j := by
  have inv := Rat.mul_inv_cancel denominator (by grind)
  calc
    _=(t^2*amp)*(denominator*denominator⁻¹) := by rw [inv]; grind
    _=(t*(t*denominator*amp))*denominator⁻¹ := by grind
    _=(drive*(t*odd))*denominator⁻¹ := by rw [step]; grind
    _=(drive*j)*(denominator*denominator⁻¹) := by rw [factored]; grind
    _=_ := by rw [inv]; grind

/-- Two opposite carriers k,l first beat at k+l, order
2(k+l−2); same-sign contributions at that harmonic are separated
by four or more powers. -/
theorem first_harmonic_order (k l : Int) (hk : 1≤k) (hl : 1≤l) :
    2*(k-1)+2*(l-1)=2*(k+l-2) ∧
    (k≥l → 2*(k-1)+2*(l-1)≥2*((k-l)-2)+4) := by omega

end LQG.Phenomenology.ExponentialLowestVolumeHarmonicSignal
