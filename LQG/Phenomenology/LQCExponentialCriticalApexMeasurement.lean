import LQG.Phenomenology.LQCExponentialCriticalEscapeThreshold

/-! The critical log shell's divergent leading norm is uniform in
its log momentum label. This bound holds for arbitrary positive
indicator/measurement bins, and controls the cumulative error of
the *real energy-shell coordinates* against the value at the apex. -/
namespace LQG.Phenomenology.ExponentialCriticalApexMeasurement
open Lean.Grind
open LQG.Phenomenology.ExponentialCriticalEscapeThreshold

def total (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => total f n+f n

theorem scale_sum (q : Rat) (N : Nat) :
    (1-q)*total (fun j=>q^j) N=1-q^N := by
  induction N with
  | zero => simp [total] <;> grind
  | succ n ih => simp only [total,Lean.Grind.Semiring.pow_succ]; grind

theorem positive_power (q : Rat) (hq : 0<q) (n : Nat) : 0<q^n := by
  induction n with
  | zero => simp; decide +kernel
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ]
    exact Rat.mul_pos ih hq

/-- An ambient smooth cross-density has a bounded first derivative.
This is the exact positive-cone L1 displacement from its apex. -/
theorem source_at_apex (H : Rat → Rat → Rat) (C r E : Rat)
    (hr : 0<r) (hp : 0<E) (he : E<r^2)
    (lip : ∀s P,0≤s → 0≤P →
      -C*(s+P)≤H s P-H 0 0 ∧ H s P-H 0 0≤C*(s+P)) :
    -C*r≤H (vol r E) (scalar r E)-H 0 0 ∧
      H (vol r E) (scalar r E)-H 0 0≤C*r := by
  have good := admissible E r hp hr he
  have h := lip (vol r E) (scalar r E) (by grind) (by grind)
  have s : vol r E+scalar r E=r := by unfold vol scalar; grind
  rw [s] at h; exact h

private theorem cumulative (q C h : Rat) (hs : 0≤C) (hq : 0<q)
    (u m : Nat→Rat) (N : Nat)
    (mass : ∀j,j<N → -C*q^j≤u j-h ∧ u j-h≤C*q^j)
    (mark : ∀j,j<N → 0≤m j ∧ m j≤1) :
    -C*total (fun i=>q^i) N≤total (fun i=>m i*u i) N-h*total m N ∧
    total (fun i=>m i*u i) N-h*total m N≤C*total (fun i=>q^i) N := by
  induction N with
  | zero => simp [total] <;> grind
  | succ n ih =>
    have t := ih (by intro j hj; exact mass j (by omega))
      (by intro j hj; exact mark j (by omega))
    have a := mass n (by omega)
    have b := mark n (by omega)
    have lm := Rat.mul_le_mul_of_nonneg_right a.1 b.1
    have um := Rat.mul_le_mul_of_nonneg_right a.2 b.1
    have pos := Rat.mul_nonneg hs (show 0≤q^n by have := positive_power q hq n; grind)
    have cm := Rat.mul_le_mul_of_nonneg_left b.2 pos
    simp only [total]; grind

/-- For N equally spaced logarithmic shells and arbitrary bounded
measurement bins, the unnormalized deviation from constant
apex density has an N-independent bound C/(1-q).
The physical chart r=q^j is used at every measured site. -/
theorem source_uniformity (q C E : Rat) (hq : 0<q) (hq1 : q<1) (hs : 0≤C)
    (hE : 0<E) (H : Rat → Rat → Rat) (m : Nat→Rat) (N : Nat)
    (admit : ∀j,j<N → E<(q^j)^2)
    (lip : ∀s P,0≤s → 0≤P →
      -C*(s+P)≤H s P-H 0 0 ∧ H s P-H 0 0≤C*(s+P))
    (mark : ∀j,j<N → 0≤m j ∧ m j≤1) :
    let u := fun (j:Nat)=>H (vol (q^j) E) (scalar (q^j) E);
    -C≤(1-q)*(total (fun i=>m i*u i) N-H 0 0*total m N) ∧
    (1-q)*(total (fun i=>m i*u i) N-H 0 0*total m N)≤C := by
  let u := fun (j:Nat)=>H (vol (q^j) E) (scalar (q^j) E)
  have per : ∀j,j<N → -C*q^j≤u j-H 0 0 ∧ u j-H 0 0≤C*q^j := by
    intro j hj
    exact source_at_apex H C (q^j) E (positive_power q hq j) hE (admit j hj) lip
  have t := cumulative q C (H 0 0) hs hq u m N per mark
  have l := Rat.mul_le_mul_of_nonneg_left t.1 (show 0≤1-q by grind)
  have h := Rat.mul_le_mul_of_nonneg_left t.2 (show 0≤1-q by grind)
  have ge := scale_sum q N
  have markge := congrArg (fun x:Rat=>x*C) ge
  have pos := Rat.mul_nonneg hs (show 0≤q^N by have := positive_power q hq N; grind)
  change -C≤(1-q)*(total (fun i=>m i*u i) N-H 0 0*total m N) ∧ _ 
  grind

end LQG.Phenomenology.ExponentialCriticalApexMeasurement
