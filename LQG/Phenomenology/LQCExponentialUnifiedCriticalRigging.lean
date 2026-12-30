import LQG.Phenomenology.LQCExponentialCriticalApexMeasurement

/-! One ordinary gauge average for hard traces and log-conditioned
soft states of the original critical escape sector. On the exact
logarithmic chart a smooth hard trace vanishes at its apex. Hence its
interference against a bounded soft profile costs O(1/sqrt(log)),
even after an arbitrary positive scalar-momentum detector. -/
namespace LQG.Phenomenology.ExponentialUnifiedCriticalRigging
open Lean.Grind
open LQG.Phenomenology.ExponentialCriticalApexMeasurement

structure Amplitude where
  re : Rat
  im : Rat

def normSq (u : Amplitude) := u.re^2+u.im^2
def dot (u v : Amplitude) := u.re*v.re+u.im*v.im
def combine (u v : Amplitude) (z : Rat) : Amplitude :=
  ⟨u.re+z*v.re,u.im+z*v.im⟩

theorem true_coherent_norm (u v : Amplitude) (z : Rat) :
    normSq (combine u v z)=normSq u+z^2*normSq v+2*z*dot u v := by
  unfold normSq combine dot; grind

theorem mixed_total (u v : Nat→Amplitude) (w : Nat→Rat) (z : Rat) (N : Nat) :
    total (fun i=>w i*normSq (combine (u i) (v i) z)) N =
    total (fun i=>w i*normSq (u i)) N+z^2*total (fun i=>w i*normSq (v i)) N+
    2*z*total (fun i=>w i*dot (u i) (v i)) N := by
  induction N with
  | zero => simp [total] <;> grind
  | succ n ih =>
    simp only [total]
    rw [ih,true_coherent_norm]; grind

private theorem cross_sum (q C : Rat) (hq : 0<q) (hc : 0≤C) (b w : Nat→Rat) (N : Nat)
    (decay : ∀i,i<N → -C*q^i≤b i ∧ b i≤C*q^i)
    (det : ∀i,i<N → 0≤w i ∧ w i≤1) :
    -C*total (fun i=>q^i) N≤total (fun i=>w i*b i) N ∧
    total (fun i=>w i*b i) N≤C*total (fun i=>q^i) N := by
  induction N with
  | zero => simp [total] <;> grind
  | succ n ih =>
    have tl := ih (by intro i h; exact decay i (by omega)) (by intro i h; exact det i (by omega))
    have p := decay n (by omega)
    have d := det n (by omega)
    have s := Rat.mul_nonneg hc (show 0≤q^n by have := positive_power q hq n; grind)
    have a := Rat.mul_le_mul_of_nonneg_left p.1 d.1
    have b := Rat.mul_le_mul_of_nonneg_left p.2 d.1
    have c := Rat.mul_le_mul_of_nonneg_right d.2 s
    simp only [total]; grind

/-- No arbitrary dephasing is applied: include the complete complex
input first. The same true norm splits after the O(z) cross estimate.
Here z is the soft preparation filter, asymptotic to 1/sqrt(log).
q is the ratio of successive radial shells, independent of N. -/
theorem conditioned_split (q C z : Rat) (hq : 0<q) (h1 : q<1) (hc : 0≤C) (hz : 0≤z)
    (u v : Nat→Amplitude) (w : Nat→Rat) (N : Nat)
    (hard : ∀i,i<N → -C*q^i≤dot (u i) (v i) ∧ dot (u i) (v i)≤C*q^i)
    (det : ∀i,i<N → 0≤w i ∧ w i≤1) :
    let miss := total (fun i=>w i*normSq (combine (u i) (v i) z)) N-
                total (fun i=>w i*normSq (u i)) N-z^2*total (fun i=>w i*normSq (v i)) N;
    -2*z*C≤(1-q)*miss ∧ (1-q)*miss≤2*z*C := by
  have x := cross_sum q C hq hc (fun i=>dot (u i) (v i)) w N hard det
  have a := Rat.mul_le_mul_of_nonneg_left x.1 (show 0≤1-q by grind)
  have b := Rat.mul_le_mul_of_nonneg_left x.2 (show 0≤1-q by grind)
  have g := congrArg (fun v:Rat=>C*v) (scale_sum q N)
  have pos := Rat.mul_nonneg hc (show 0≤q^N by have := positive_power q hq N; grind)
  have posZ : 0≤2*z := by grind
  have lower := Rat.mul_le_mul_of_nonneg_left (show -C≤
      (1-q)*total (fun i=>w i*dot (u i) (v i)) N by grind) posZ
  have upper := Rat.mul_le_mul_of_nonneg_left (show
      (1-q)*total (fun i=>w i*dot (u i) (v i)) N≤C by grind) posZ
  change -2*z*C≤_ ∧ _≤2*z*C
  rw [mixed_total]
  grind

/-- Keeping log labels y≥α in the soft physical norm corresponds to
an honest prelimit scalar-momentum cutoff. With L=log(E0/E) and an
energy-resolution shift s, its moving cut differs from α only by the
declared |log s|/L term; this identity tracks its sign exactly. -/
theorem moving_detector (L Lres logS α boundary : Rat)
    (scale : L=Lres-logS) (cut : L*boundary=α*Lres) :
    L*(boundary-α)=α*logS := by grind

end LQG.Phenomenology.ExponentialUnifiedCriticalRigging
