import LQG.Phenomenology.HorizonSineMeasure

/-!
# All finite levels and puncture numbers: exact vacuum Verlinde dimension
The trigonometric closed form below is *derived* from the finite spin-half
fusion rule, rather than used as a numerical formula or an assumed dimension.
The associated transition amplitude is proved for every integrable endpoint.
The fusion rule describing SU(2)_k conformal blocks is the physics input.
-/
namespace LQG.Phenomenology.Horizon

open scoped BigOperators
noncomputable section

def amplitude (k n j : ℕ) : ℝ :=
  (2 / ((k:ℝ)+2)) * ∑ d ∈ Finset.range (k+1), mode k d 0 * mode k d j * eig k d ^ n

theorem upper_dirichlet (k d : ℕ) : mode k d (k+1) = 0 := by
  have hk : ((k:ℝ)+2) ≠ 0 := by positivity
  unfold mode phase
  have h : (((k+1:ℕ):ℝ)+1) * ((d+1:ℕ)*Real.pi/((k:ℝ)+2)) =
      ((d+1:ℕ):ℝ) * Real.pi := by push_cast; field_simp [hk]; ring
  rw [h, Real.sin_nat_mul_pi]

theorem mode_bottom (k d : ℕ) : eig k d * mode k d 0 = mode k d 1 := by
  unfold eig mode
  norm_num
  rw [Real.sin_two_mul]
  ring

theorem mode_interior (k d j : ℕ) :
    eig k d * mode k d (j+1) = mode k d j + mode k d (j+2) := by
  let a := phase k (d+1)
  let u := ((j:ℝ)+2)*a
  have hm : ((j:ℝ)+1)*a=u-a := by dsimp [u]; ring
  have hp : (((j+2:ℕ):ℝ)+1)*a=u+a := by dsimp [u]; push_cast; ring
  have hc : (((j+1:ℕ):ℝ)+1)*a=u := by dsimp [u]; push_cast; ring
  unfold mode eig
  change 2*Real.cos a * Real.sin ((((j+1:ℕ):ℝ)+1)*a) =
    Real.sin (((j:ℝ)+1)*a) + Real.sin ((((j+2:ℕ):ℝ)+1)*a)
  rw [hm,hp,hc,Real.sin_sub,Real.sin_add]
  ring

theorem amplitude_top (k n : ℕ) : amplitude k n (k+1) = 0 := by simp [amplitude,upper_dirichlet]

theorem amplitude_vacuum_step (k n : ℕ) : amplitude k (n+1) 0 = amplitude k n 1 := by
  unfold amplitude
  apply congrArg (fun x : ℝ => (2 / ((k:ℝ)+2)) * x)
  apply Finset.sum_congr rfl
  intro d _
  rw [pow_succ, ← mode_bottom]
  ring

theorem amplitude_interior_step (k n j : ℕ) :
    amplitude k (n+1) (j+1) = amplitude k n j + amplitude k n (j+2) := by
  unfold amplitude
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply congrArg (fun x : ℝ => (2 / ((k:ℝ)+2)) * x)
  apply Finset.sum_congr rfl
  intro d _
  rw [pow_succ]
  calc
    _ = (mode k d 0 * eig k d ^ n) * (eig k d * mode k d (j+1)) := by ring
    _ = _ := by rw [mode_interior]; ring

theorem channels_are_amplitudes {k n j : ℕ} (hj : j ≤ k+1) :
    (channels k n j : ℝ) = amplitude k n j := by
  induction n generalizing j with
  | zero =>
    by_cases h : j ≤ k
    · simpa [channels, amplitude] using (sine_vacuum_orthogonal k j h).symm
    · have he : j=k+1 := by omega
      rw [he, beyond_level (by omega), Nat.cast_zero, amplitude_top]
  | succ n ih =>
    cases j with
    | zero =>
      exact (ih (j:=1) (by omega)).trans (amplitude_vacuum_step k n).symm
    | succ j =>
      by_cases h : j+1≤k
      · rw [channels, ite_eq_left h, Nat.cast_add, ih (j:=j) (by omega), ih (j:=j+2) (by omega),
          amplitude_interior_step]
      · have he : j+1=k+1 := by omega
        rw [he, beyond_level (by omega), Nat.cast_zero, amplitude_top]

/-- Explicit dimension of the finite-k SU(2) Chern–Simons vacuum sector for
n labeled spin-half punctures on a sphere, including its normalization. -/
theorem verlinde_half (k n : ℕ) :
    (channels k n 0 : ℝ) =
      (2 / ((k:ℝ)+2)) * ∑ d ∈ Finset.range (k+1),
        Real.sin (phase k (d+1))^2 * (2 * Real.cos (phase k (d+1)))^n := by
  simpa [amplitude, mode, eig, sq] using
    (channels_are_amplitudes (k:=k) (n:=n) (j:=0) (by omega))

end
end LQG.Phenomenology.Horizon

#print axioms LQG.Phenomenology.Horizon.verlinde_half
