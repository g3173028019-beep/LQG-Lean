import LQG.Kinematics.KSQSDOneRecipeClock

/-! Exact finite-propagation core for the *unclamped* squared-frequency
operator. P n is the low-volume spectral cutoff advanced n one-site
steps. No assumption that any cutoff commutes with the operator. -/
namespace LQG.Kinematics.KSQSDFrequencyVolumeBarrier
open Lean.Grind

section Layers
variable {R : Type} [Ring R]

theorem propagation (B : R) (P : Nat → R)
    (h0 : P 0*P 0=P 0)
    (h : ∀ n, P n*B*P (n+1)=P n*B) (n : Nat) :
    P 0*B^n*P n=P 0*B^n := by
  induction n with
  | zero => simpa [Semiring.pow_zero,Semiring.mul_one] using h0
  | succ n ih =>
    have t := h n
    rw [Semiring.pow_succ, ←Semiring.mul_assoc (P 0) (B^n) B]
    calc
      (P 0*B^n*B)*P (n+1)
        = (P 0*B^n)*(P n*B*P (n+1)) := by
          rw [←Semiring.mul_assoc (P 0*B^n) (P n*B) (P (n+1)),
            ←Semiring.mul_assoc (P 0*B^n) (P n) B, ih]
      _ = (P 0*B^n)*B := by rw [t, ←Semiring.mul_assoc, ih]

/-- Every low-volume wing of the m-th true power is exactly equal to
the power of the operator compressed to the outermost reached layer. -/
theorem compressed_power (B : R) (P : Nat → R)
    (h0 : P 0*P 0=P 0)
    (h : ∀ n, P n*B*P (n+1)=P n*B)
    (nested : ∀ i j, i≤j → P i*P j=P i) (m : Nat) :
    P 0*B^m=P 0*(P m*B*P m)^m := by
  have guard (n : Nat) (hn : n≤m) : P 0*B^n*P m=P 0*B^n := by
    have a := propagation B P h0 h n
    have c := nested n m hn
    calc
      P 0*B^n*P m = P 0*B^n*(P n*P m) := by
        rw [←Semiring.mul_assoc, a]
      _ = P 0*B^n := by rw [c,a]
  have strong (n : Nat) (hn : n≤m) : P 0*B^n=P 0*(P m*B*P m)^n := by
    induction n with
    | zero => simp [Semiring.pow_zero]
    | succ n ih =>
      have inode := ih (by omega)
      have g := guard n (by omega)
      have g1 := guard (n+1) hn
      rw [Semiring.pow_succ, ←Semiring.mul_assoc] at g1
      rw [Semiring.pow_succ, Semiring.pow_succ]
      rw [←Semiring.mul_assoc (P 0) (B^n) B,
        ←Semiring.mul_assoc (P 0) ((P m*B*P m)^n) (P m*B*P m), ←inode,
        ←Semiring.mul_assoc (P 0*B^n) (P m*B) (P m),
        ←Semiring.mul_assoc (P 0*B^n) (P m) B,g,g1]
  exact strong m (by omega)
end Layers

/-- Negative mean energy and its norm bound give the mean volume floor
on the genuine positive classical trajectory, without any inert sites. -/
theorem mean_floor (a e H b : Rat) (ha : 0≤a) (he : -H≤e)
    (hb : b= -2*a*e) : b≤2*a*H := by
  have t:=OrderedRing.mul_nonneg ha (show 0≤H+e by grind)
  grind

/-- In an energy basis this scalar is the exact commutator entry.
Arbitrarily small gaps are inconsistent with a large norm witness at
bounded valence once the genuine volume matrix is bounded. -/
theorem gap_product (D V sd sv : Rat) (hV : 0≤V)
    (hs : 0≤sd) (u : D≤sd) (w : V≤sv) : D*V≤sd*sv := by
  have z:=OrderedRing.mul_nonneg (show 0≤sd-D by grind) hV
  have y:=OrderedRing.mul_nonneg hs (show 0≤sv-V by grind)
  grind

#print axioms compressed_power
#print axioms mean_floor
end LQG.Kinematics.KSQSDFrequencyVolumeBarrier
