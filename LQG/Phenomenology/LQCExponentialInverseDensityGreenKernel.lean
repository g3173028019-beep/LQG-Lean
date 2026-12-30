import LQG.Phenomenology.LQCExponentialEllipticDensitySpectralMeasure

/-! Grounded Green kernel for inverse geometric density. This is a
positive quadratic-form kernel, not a bounded inverse operator and
not the inverse of the constraint. The physical edge is at site 1.
The infinity branch is selected by the divergent chain resistance. -/
namespace LQG.Phenomenology.ExponentialInverseDensityGreenKernel
open LQG.Phenomenology.ExponentialEllipticDensitySpectralMeasure
open Lean.Grind

def green (n m : Nat) : Rat := oddH (min n m)

def flux (n m : Nat) : Rat :=
  (2*(n:Rat)+1)*(green (n+1) m-green n m)

/-- Exact one-source edge current in the original lattice.
Beyond the source the current vanishes; it is not sent into
a fictitious absorbing right boundary. -/
theorem current (n m : Nat) : flux n m=if n<m then 1 else 0 := by
  by_cases h : n<m
  · have a : n+1≤m := by omega
    have b : n≤m := by omega
    simp only [flux, green, Nat.min_eq_left a, Nat.min_eq_left b, ite_eq_left h]
    exact oddH_flux n
  · have a : m≤n := by omega
    have b : m≤n+1 := by omega
    simp [flux,green,Nat.min_eq_right a,Nat.min_eq_right b,h] <;> grind

/-- Taking the actual divergence at every positive site gives
the unit impulse, including when the source is the first site. -/
theorem inverse_row (n m : Nat) :
    flux n m-flux (n+1) m=if n+1=m then 1 else 0 := by
  rw [current,current]
  split <;> split <;> split <;> first | omega | decide +kernel

def response (n : Nat) : List (Nat × Rat) → Rat
  | [] => 0
  | t::ts => t.2*green n t.1+response n ts

def thresholdCharge : List (Nat × Rat) → Rat
  | [] => 0
  | t::ts => t.2*oddH t.1+thresholdCharge ts

/-- For arbitrary finitely many reduced source coefficients, the
inverse candidate has a constant reduced tail *exactly* equal to
the threshold charge. The unreduced tail grows as √n. -/
theorem inverse_tail (n : Nat) (s : List (Nat × Rat))
    (outside : ∀ i∈s, i.1≤n) : response n s=thresholdCharge s := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    have ht := outside t (by simp)
    have rest : ∀i∈ts, i.1≤n := fun i hi => outside i (by simp [hi])
    simp only [response,thresholdCharge,green,Nat.min_eq_right ht, ih rest]

theorem inverse_tail_dark_iff (n : Nat) (s : List (Nat × Rat))
    (outside : ∀ i∈s, i.1≤n) : response n s=0 ↔ thresholdCharge s=0 := by
  rw [inverse_tail n s outside]

theorem two_site_cancellation : thresholdCharge [(1,4),(2,-3)]=0 := by decide +kernel
theorem smallest_inverse_diagonal : 2*1*green 1 1=2 := by decide +kernel
theorem second_inverse_diagonal : 2*2*green 2 2=16/3 := by decide +kernel

end LQG.Phenomenology.ExponentialInverseDensityGreenKernel
