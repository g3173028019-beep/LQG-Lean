import LQG.SpinFoam.MelonLossAlgebra

/-! Uniform scalar bound for differentiating the true contractive
Abel multipliers in phase coordinates. Write r in [0,1], δ=1-r.
A derivative of a damping power r^n may cost factors of n, but if
each derivative of r is O(δ) the factors are compensated without
any uniform radial gap. For arbitrary k≤n we prove
(nδ)^k r^(n-k) ≤ (2k)^k. No infinite sum or analysis is imported.
This is the algebraic ingredient of compact-patch nonstationary
phase estimates for the actual chart Fourier series. -/
namespace LQG.SpinFoam.DampedDerivative
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R]
attribute [local instance] Semiring.natCast

theorem pow_nonnegative (r : R) (hr : 0≤r) (n : Nat) : 0≤r^n := by
  induction n with
  | zero => rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
  | succ n ih =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_nonneg ih hr

theorem pow_le_one (r : R) (hr : 0≤r) (h1 : r≤1) (n : Nat) : r^n≤1 := by
  induction n with
  | zero => rw [Semiring.pow_zero];exact le_refl _
  | succ n ih =>
    rw [Semiring.pow_succ]
    have H:=OrderedRing.mul_le_mul_of_nonneg_right ih hr
    exact IsPreorder.le_trans _ _ _ (by simpa only [Semiring.one_mul] using H) h1

theorem power_monotone (r s : R) (hr : 0≤r) (hrs : r≤s) (n : Nat) : r^n≤s^n := by
  have hs:0≤s := IsPreorder.le_trans _ _ _ hr hrs
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero];exact le_refl _
  | succ n ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    have H:=OrderedRing.mul_le_mul_of_nonneg_right ih hr
    have H' := OrderedRing.mul_le_mul_of_nonneg_left hrs (pow_nonnegative s hs n)
    exact IsPreorder.le_trans _ _ _ H H'

theorem pow_times (r : R) (m k : Nat) : r^(m*k)=(r^m)^k := by
  induction k with
  | zero => simp only [Nat.mul_zero,Semiring.pow_zero]
  | succ k ih =>
    rw [Nat.mul_succ,Semiring.pow_add,ih,Semiring.pow_succ]

theorem decay_first (r δ : R) (hr : 0≤r) (h1:r≤1) (hd : δ=1-r) (n : Nat) :
    ((n+1:Nat):R)*δ*r^n≤1 := by
  have d0:0≤δ := by grind
  induction n with
  | zero =>
    rw [Semiring.pow_zero]
    simp only [Semiring.natCast_succ,Semiring.natCast_zero]
    grind
  | succ n ih =>
    have H:=OrderedRing.mul_le_mul_of_nonneg_left ih hr
    have J:=OrderedRing.mul_le_mul_of_nonneg_left (pow_le_one r hr h1 (n+1)) d0
    rw [Semiring.pow_succ] at J ⊢
    rw [Semiring.natCast_succ]
    have E:((Nat.succ n:R))=((n+1:Nat):R) := rfl
    rw [E]
    grind

theorem decay_block (r δ : R) (hr : 0≤r) (h1:r≤1) (hd : δ=1-r) (m : Nat) :
    ((m+2:Nat):R)*δ*r^m≤2 := by
  have d0:0≤δ := by grind
  have A:=decay_first r δ hr h1 hd m
  have B:=OrderedRing.mul_le_mul_of_nonneg_left (pow_le_one r hr h1 m) d0
  rw [show m+2=(m+1)+1 by omega,Semiring.natCast_succ]
  grind

theorem block_index_bound (n k : Nat) (hk:0<k) (hkN:k≤n) :
    let m:=(n-k)/k
    k*m≤n-k ∧ n≤k*(m+2) := by
  dsimp only
  have H:=Nat.div_add_mod (n-k) k
  have H' := Nat.mod_lt (n-k) hk
  rw [Nat.mul_add]
  omega

theorem damped_power_uniform (r δ : R) (hr : 0≤r) (h1 : r≤1)
    (hd : δ=1-r) (n k : Nat) (hk : 0<k) (hkN : k≤n) :
    ((n:R)*δ)^k*r^(n-k)≤(2*(k:R))^k := by
  let m:=(n-k)/k
  obtain ⟨M,N⟩:=block_index_bound n k hk hkN
  change k*m≤n-k at M
  change n≤k*(m+2) at N
  have d0:0≤δ := by grind
  have n0:0≤(n:R) := by
    simpa only [Semiring.natCast_zero] using (OrderedRing.natCast_le_natCast_of_le (R:=R) 0 n (Nat.zero_le n))
  have k0:0≤(k:R) := by
    simpa only [Semiring.natCast_zero] using (OrderedRing.natCast_le_natCast_of_le (R:=R) 0 k (Nat.zero_le k))
  have N':(n:R)≤(k:R)*((m+2:Nat):R) := by
    have H:=OrderedRing.natCast_le_natCast_of_le (R:=R) n (k*(m+2)) N
    simpa only [Semiring.natCast_mul] using H
  have S : r^(n-k)≤(r^m)^k := by
    have H:n-k=m*k+(n-k-m*k) := by rw [Nat.mul_comm m k];omega
    have P:r^(n-k)=(r^m)^k*r^(n-k-m*k) := by
      calc
        _ = r^(m*k+(n-k-m*k)) := congrArg (fun i:Nat=>r^i) H
        _ = _ := by rw [Semiring.pow_add,pow_times]
    rw [P]
    have L:=OrderedRing.mul_le_mul_of_nonneg_left (pow_le_one r hr h1 (n-k-m*k))
      (pow_nonnegative (r^m) (pow_nonnegative r hr m) k)
    simpa only [Semiring.mul_one] using L
  have E : (n:R)*δ*r^m≤2*(k:R) := by
    have P:=OrderedRing.mul_le_mul_of_nonneg_right N' d0
    have Q:=OrderedRing.mul_le_mul_of_nonneg_right P (pow_nonnegative r hr m)
    have T:=OrderedRing.mul_le_mul_of_nonneg_left (decay_block r δ hr h1 hd m) k0
    grind
  have nn : 0≤(n:R)*δ := OrderedRing.mul_nonneg n0 d0
  have A:=OrderedRing.mul_le_mul_of_nonneg_left S (pow_nonnegative _ nn k)
  have B:=power_monotone ((n:R)*δ*r^m) (2*(k:R))
    (OrderedRing.mul_nonneg nn (pow_nonnegative r hr m)) E k
  calc
    _ ≤ ((n:R)*δ)^k*(r^m)^k := A
    _ = ((n:R)*δ*r^m)^k := (CommSemiring.mul_pow _ _ _).symm
    _ ≤ _ := B

theorem damped_power_zero (r : R) (hr : 0≤r) (h1:r≤1) (n : Nat) :
    r^n≤1 := pow_le_one r hr h1 n

#print axioms decay_first
#print axioms block_index_bound
#print axioms damped_power_uniform
end LQG.SpinFoam.DampedDerivative
