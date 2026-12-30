import LQG.Kinematics.KSQSDFrequencyVolumeBarrier

/-! A nonzero differential of the *raw* clock probability forces a
finite squared-frequency cross moment before taking a spectral root.
This also checks that a clamp outside the initial moment guard cannot
change that moment on the guarded vectors. -/
namespace LQG.Kinematics.KSQSDRawScalarTerminalMoment
open Lean.Grind

section Moments
variable {F : Type} [Ring F]

/-- Left/right expansion of the unscaled commutator derivative. -/
def crossDiff (E : Nat → Nat → F) : Nat → Nat → Nat → F
  | 0, l, r => E l r
  | n+1, l, r => crossDiff E n (l+1) r - crossDiff E n l (r+1)

/-- If no projected power through m can reach the observed sector, all
cross commutator derivatives through 2m+1 vanish. The hypothesis on E
is the true orthogonal projection on both matrix-element wings. -/
theorem absent (E : Nat → Nat → F) (m : Nat)
    (h : ∀ i j, i≤m ∨ j≤m → E i j=0)
    (n l r : Nat) (hn : n+l+r≤2*m+1) : crossDiff E n l r=0 := by
  induction n generalizing l r with
  | zero => exact h l r (by omega)
  | succ n ih =>
    have h1 := ih (l+1) r (by omega)
    have h2 := ih l (r+1) (by omega)
    simp [crossDiff,h1,h2]; grind

theorem reachable (E : Nat → Nat → F) (m : Nat)
    (hn : crossDiff E (2*m) 0 0≠0) :
    ∃ i j, (i≤m ∨ j≤m) ∧ E i j≠0 := by
  apply Classical.byContradiction
  intro h
  have h0 (i j : Nat) (hp : i≤m ∨ j≤m) : E i j=0 := by
    apply Classical.byContradiction
    intro hh
    exact h ⟨i,j,hp,hh⟩
  exact hn (absent E m h0 (2*m) 0 0 (by omega))
end Moments

section Guard
variable {R : Type} [Ring R]

theorem guarded_powers (B C : R) (P : Nat → R) (m : Nat)
    (h0 : P 0*P 0=P 0)
    (h : ∀ n, P n*B*P (n+1)=P n*B)
    (g : ∀ n, P n*C*P (n+1)=P n*C)
    (nested : ∀ i j, i≤j → P i*P j=P i)
    (eq : P m*B*P m=P m*C*P m) : P 0*B^m=P 0*C^m := by
  have t:=KSQSDFrequencyVolumeBarrier.compressed_power B P h0 h nested m
  have s:=KSQSDFrequencyVolumeBarrier.compressed_power C P h0 g nested m
  rw [t,s,eq]
end Guard

#print axioms reachable
#print axioms guarded_powers
end LQG.Kinematics.KSQSDRawScalarTerminalMoment
