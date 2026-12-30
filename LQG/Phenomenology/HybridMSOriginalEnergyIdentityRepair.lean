import LQG.Phenomenology.HybridMSOriginalGreenRepair
import LQG.Phenomenology.HybridMSOriginalEnergyRepair

/-! The original physical homogeneous Q's energy form is exactly the
edge norm used in the compact inverse source construction. Explicit
finite summation by parts includes the genuine decoupled endpoint and
no boundary term at infinity on the physical finite core. -/
namespace LQG.Phenomenology.HybridMSOriginalEnergyIdentityRepair
open HybridMSOriginalGreenRepair (originalQ reducedQ edgeFlux physical_reduced_row)
open HybridMSOriginalEnergyRepair (grad chi)
open scoped BigOperators
set_option maxHeartbeats 400000

noncomputable def chiR (f : ℕ → ℝ) (n : ℕ) : ℝ := Real.sqrt (n:ℝ)*f n
lemma chiR_zero (f : ℕ→ℝ) : chiR f 0=0 := by simp [chiR]

lemma finite_row_pair (c : ℝ) (f : ℕ → ℝ) (hf0 : f 0=0) (n : ℕ) :
    f n*originalQ c f n =
      chiR f n*(edgeFlux c (chiR f) (n-1)-edgeFlux c (chiR f) n) := by
  have hfun : (fun k => chiR f k/Real.sqrt (k:ℝ))=f := by
    funext k
    by_cases hk : k=0
    · simp [hk,chiR,hf0]
    · have h : 0<Real.sqrt (k:ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
      unfold chiR
      field_simp [h.ne']
  have hrow : originalQ c f n=reducedQ c (chiR f) n := by
    by_cases hn : n=0
    · simp [hn,originalQ,reducedQ]
    · rw [← physical_reduced_row c (chiR f) n (Nat.pos_of_ne_zero hn) (chiR_zero f),hfun]
  rw [hrow]
  unfold reducedQ chiR
  ring

/-- Exact finite summation by parts for the original flux representation.
The endpoint term is exhibited, not assumed to vanish. -/
theorem original_flux_summation_by_parts (χ F : ℕ→ℝ) (hzero : χ 0=0) (M : ℕ) :
    (∑ n ∈ Finset.range M, χ n*(F (n-1)-F n)) + χ M*F (M-1) =
      ∑ n ∈ Finset.range M, (χ (n+1)-χ n)*F n := by
  induction M with
  | zero => simp [hzero]
  | succ M ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.succ_sub_one]
    linarith [show χ M*(F (M-1)-F M) + χ (M+1)*F M =
      χ M*F (M-1)+(χ (M+1)-χ M)*F M by ring]

/-- Original real finite-core energy identity with exactly the physical
source coefficients and exact original finite endpoint. -/
theorem original_real_energy_identity (c : ℝ) (f : ℕ → ℝ)
    (hf0 : f 0=0) (M : ℕ) (hf : ∀ n, M≤n → f n=0) :
    (∑' n : ℕ, f n*originalQ c f n) =
      ∑' n : ℕ, c*((n:ℝ)+1/2)*(chiR f (n+1)-chiR f n)^2 := by
  rw [tsum_eq_sum (s := Finset.range M)
    (fun n hn => by rw [hf n (Nat.le_of_not_gt (fun h=>hn (Finset.mem_range.mpr h))),zero_mul])]
  rw [tsum_eq_sum (s := Finset.range M) (fun n hn => by
    have hmn : M≤n := Nat.le_of_not_gt (fun h=>hn (Finset.mem_range.mpr h))
    simp [chiR,hf n hmn,hf (n+1) (by omega)])]
  rw [Finset.sum_congr rfl (fun n _ => finite_row_pair c f hf0 n)]
  have h := original_flux_summation_by_parts (chiR f) (edgeFlux c (chiR f)) (chiR_zero f) M
  have hM : chiR f M=0 := by simp [chiR,hf M le_rfl]
  rw [hM,zero_mul,add_zero] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro n hn
  unfold edgeFlux
  ring

/-- Actual complex row from the two real components of the real Jacobi
coefficients, equivalent to the original scalar complex linear row. -/
noncomputable def originalQComplex (c : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  (originalQ c (fun k => (f k).re) n : ℂ) +
    Complex.I*(originalQ c (fun k => (f k).im) n : ℂ)

theorem original_complex_row (c : ℝ) (f : ℕ→ℂ) (n : ℕ) :
    originalQComplex c f n =
      (c:ℂ)*( (2*(n:ℝ)^2:ℝ) • f n
        - (((n:ℝ)+1/2)*Real.sqrt ((n:ℝ)*((n:ℝ)+1))) • f (n+1)
        - (((n:ℝ)-1/2)*Real.sqrt ((n:ℝ)*((n:ℝ)-1))) • f (n-1)) := by
  apply Complex.ext
  · simp [originalQComplex, originalQ,Complex.mul_re,Complex.sub_re,Complex.real_smul] <;> ring
  · simp [originalQComplex, originalQ,Complex.mul_im,Complex.sub_im,Complex.real_smul] <;> ring

lemma original_complex_pair (c : ℝ) (f : ℕ→ℂ) (n : ℕ) :
    ((starRingEnd ℂ) (f n)*originalQComplex c f n).re =
      (f n).re*originalQ c (fun k => (f k).re) n+
      (f n).im*originalQ c (fun k => (f k).im) n := by
  simp [originalQComplex,Complex.mul_re,Complex.mul_im]

lemma reduced_complex_parts (f : ℕ→ℂ) (n : ℕ) :
    (chi f n).re=chiR (fun k => (f k).re) n ∧
    (chi f n).im=chiR (fun k => (f k).im) n := by
  simp [chi,chiR,Complex.mul_re,Complex.mul_im]

/-- The complex Hilbert finite-core energy identity for the actual Q.
This joins the original physical row and the actual compact source's
edge norm, preserving both real and imaginary components. -/
theorem original_complex_energy_identity (c : ℝ) (f : ℕ→ℂ) (hc : 0≤c)
    (hf0 : f 0=0) (M : ℕ) (hf : ∀ n, M≤n → f n=0) :
    (∑' n : ℕ, ((starRingEnd ℂ) (f n)*originalQComplex c f n).re)=
      ∑' n : ℕ, ‖grad c f n‖^2 := by
  have hr : ∀ n, M≤n → (f n).re=0 := fun n hn => by rw [hf n hn]; simp
  have hi : ∀ n, M≤n → (f n).im=0 := fun n hn => by rw [hf n hn]; simp
  have hsr : Summable (fun n => (f n).re * originalQ c (fun k => (f k).re) n) :=
    summable_of_ne_finset_zero (s:=Finset.range M)
      (fun n hn => by rw [hr n (Nat.le_of_not_gt (fun h=>hn (Finset.mem_range.mpr h))),zero_mul])
  have hsi : Summable (fun n => (f n).im * originalQ c (fun k => (f k).im) n) :=
    summable_of_ne_finset_zero (s:=Finset.range M)
      (fun n hn => by rw [hi n (Nat.le_of_not_gt (fun h=>hn (Finset.mem_range.mpr h))),zero_mul])
  simp_rw [original_complex_pair]
  rw [hsr.tsum_add hsi,original_real_energy_identity c _ (by simp [hf0]) M hr,
    original_real_energy_identity c _ (by simp [hf0]) M hi]
  have hsre : Summable (fun n : ℕ => c*((n:ℝ)+1/2)*
      (chiR (fun k => (f k).re) (n+1)-chiR (fun k => (f k).re) n)^2) :=
    summable_of_ne_finset_zero (s:=Finset.range M) (fun n hn => by
      have hmn : M≤n := Nat.le_of_not_gt (fun h=>hn (Finset.mem_range.mpr h))
      simp [chiR,hr n hmn,hr (n+1) (by omega)])
  have hsim : Summable (fun n : ℕ => c*((n:ℝ)+1/2)*
      (chiR (fun k => (f k).im) (n+1)-chiR (fun k => (f k).im) n)^2) :=
    summable_of_ne_finset_zero (s:=Finset.range M) (fun n hn => by
      have hmn : M≤n := Nat.le_of_not_gt (fun h=>hn (Finset.mem_range.mpr h))
      simp [chiR,hi n hmn,hi (n+1) (by omega)])
  rw [← hsre.tsum_add hsim]
  apply tsum_congr
  intro n
  rw [HybridMSOriginalEnergyRepair.grad_sq c f n hc, Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    (reduced_complex_parts f (n+1)).1,(reduced_complex_parts f n).1,
    (reduced_complex_parts f (n+1)).2,(reduced_complex_parts f n).2]
  ring

#print axioms original_flux_summation_by_parts
#print axioms original_real_energy_identity
#print axioms original_complex_row
#print axioms original_complex_energy_identity
end LQG.Phenomenology.HybridMSOriginalEnergyIdentityRepair
