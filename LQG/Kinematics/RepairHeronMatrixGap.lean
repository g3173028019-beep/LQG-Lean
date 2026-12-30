import LQG.Geometry.FourSpinLabelGap
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact symmetric Heron recoupling matrix and its actual eigenvalues.
The known rational four-spin continuant gap is applied to genuine
Hermitian matrix eigenvectors, by deriving the boundary recurrence
from the matrix equation. No polynomial-root premise is assumed for
an eigenvalue. The identification of the unreduced magnetic AL cubic
with this standard recoupled matrix is a separate recoupling theorem. -/
noncomputable section
namespace LQG.Kinematics.HeronMatrixGap
open LQG.Geometry.FourSpinLabelGap
open LQG.Geometry.HeronPhysicalGap
open LQG.Geometry.HeronCutEstimates
open LQG.Geometry.VolumeSpectralPolynomials (poly)
open LQG.Geometry.HermitianSpinorCriterion (Inclusion)
open Matrix Finset
open scoped Matrix

def lower (n : ℕ) (a : ℕ → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => if i.val=j.val+1 then a i.val else 0

def jacobi (n : ℕ) (a : ℕ → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  lower n a + (lower n a)ᵀ

def vecAt (n : ℕ) (u : Fin (n+1) → ℝ) (i : ℕ) : ℝ :=
  if h : i<n+1 then u ⟨i,h⟩ else 0

@[simp] theorem at_inside (n : ℕ) (u : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    vecAt n u i.val = u i := by simp [vecAt,i.isLt]

theorem at_outside (n : ℕ) (u : Fin (n+1) → ℝ) (i : ℕ) (h : n < i) :
    vecAt n u i = 0 := by simp [vecAt,show ¬ i < n+1 by omega]

theorem jacobi_hermitian (n : ℕ) (a : ℕ → ℝ) : (jacobi n a).IsHermitian := by
  ext i j
  simp [jacobi,Matrix.conjTranspose_apply,add_comm]

private theorem lower_row (n : ℕ) (a : ℕ → ℝ) (u : Fin (n+1) → ℝ)
    (i : Fin (n+1)) :
    (lower n a*ᵥu) i = if i.val=0 then 0 else a i.val*vecAt n u (i.val-1) := by
  simp only [Matrix.mulVec,dotProduct,lower,Matrix.of_apply]
  by_cases hi : i.val=0
  · rw [if_pos hi]
    apply Finset.sum_eq_zero
    intro j _
    have h : i.val≠j.val+1 := by omega
    simp [h]
  · rw [if_neg hi]
    let j : Fin (n+1) := ⟨i.val-1,by omega⟩
    rw [Finset.sum_eq_single j]
    · have hj : i.val=j.val+1 := by dsimp [j]; omega
      rw [if_pos hj]
      have he : vecAt n u (i.val-1) = u j := at_inside n u j
      rw [he]
    · intro k _ hk
      have h : i.val≠k.val+1 := by
        intro hh
        apply hk
        apply Fin.ext
        dsimp [j]
        omega
      simp [h]
    · simp

private theorem upper_row (n : ℕ) (a : ℕ → ℝ) (u : Fin (n+1) → ℝ)
    (i : Fin (n+1)) :
    ((lower n a)ᵀ*ᵥu) i = a (i.val+1)*vecAt n u (i.val+1) := by
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,lower,Matrix.of_apply]
  by_cases hi : i.val<n
  · let j : Fin (n+1) := ⟨i.val+1,by omega⟩
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
      rw [show vecAt n u (i.val+1)=u j from at_inside n u j]
    · intro k _ hk
      have h : k.val≠i.val+1 := fun he => hk (Fin.ext he)
      simp [h]
    · simp
  · have hh : n < i.val+1 := by omega
    rw [at_outside n u _ hh,mul_zero]
    apply Finset.sum_eq_zero
    intro j _
    have h : j.val≠i.val+1 := by omega
    simp [h]

theorem jacobi_row (n : ℕ) (a : ℕ → ℝ) (u : Fin (n+1) → ℝ)
    (i : Fin (n+1)) :
    (jacobi n a *ᵥu) i = (if i.val=0 then 0 else a i.val*vecAt n u (i.val-1)) +
      a (i.val+1)*vecAt n u (i.val+1) := by
  rw [jacobi,Matrix.add_mulVec]
  exact congrArg₂ (·+·) (lower_row n a u i) (upper_row n a u i)

/-- For any true nonzero eigenvector, its first component does not
vanish when every interior Jacobi bond is positive. -/
theorem first_component_nonzero (n : ℕ) (a : ℕ → ℝ) (u : Fin (n+1) → ℝ) (x : ℝ)
    (ha : ∀ k, 1≤k → k≤n → 0<a k) (hu : u≠0) (he : jacobi n a *ᵥu=x • u) :
    vecAt n u 0 ≠ 0 := by
  let z := vecAt n u
  have row0 : a 1*z 1=x*z 0 := by
    have h := congrFun he (⟨0,by omega⟩ : Fin (n+1))
    rw [jacobi_row] at h
    simpa only [if_pos rfl,if_true,zero_add,Pi.smul_apply,smul_eq_mul,← at_inside n u ⟨0,by omega⟩,z] using h
  have rows (k : ℕ) (hk : 1≤k) (hn : k≤n) :
      a k*z (k-1)+a (k+1)*z (k+1)=x*z k := by
    have h := congrFun he (⟨k,by omega⟩ : Fin (n+1))
    rw [jacobi_row] at h
    simpa only [if_neg (show k≠0 by omega),Pi.smul_apply,smul_eq_mul,
      ← at_inside n u ⟨k,by omega⟩,z] using h
  intro hzero
  change z 0 = 0 at hzero
  have all (k : ℕ) (hk : k≤n) : z k=0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _|k
      · exact hzero
      · rcases k with _|k
        · rw [hzero,mul_zero] at row0
          exact (mul_eq_zero.mp row0).resolve_left (ne_of_gt (ha 1 (by omega) (by omega)))
        · have h1 := ih (k+1) (by omega) (by omega)
          have h0 := ih k (by omega) (by omega)
          have h := rows (k+1) (by omega) (by omega)
          rw [show k+1-1=k by omega,h0,h1,mul_zero,mul_zero,zero_add] at h
          exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (ha (k+2) (by omega) (by omega)))
  apply hu
  funext i
  have h := all i.val (Nat.lt_succ_iff.mp i.isLt)
  simpa only [z,at_inside,Pi.zero_apply] using h

/-- Recover the original continuant zero from the actual finite matrix
eigenvalue equation. The end node is the genuine Dirichlet boundary
outside the cut; there is no boundary assumption on the eigenvector. -/
theorem jacobi_root (n : ℕ) (a L : ℕ → ℝ)
    (u : Fin (n+1) → ℝ) (x : ℝ) (ha : ∀ k, 1≤k → k≤n → 0<a k)
    (hL : ∀ k, 1≤k → k≤n → a k*a k=L k)
    (hu : u≠0) (he : jacobi n a *ᵥu=x • u) : poly L x (n+1)=0 := by
  let z := vecAt n u
  let P (k : ℕ) := ∏ j ∈ Finset.range k, a (j+1)
  have ps (k : ℕ) : P (k+1)=P k*a (k+1) := by
    simp only [P,Finset.prod_range_succ]
  have row0 : a 1*z 1=x*z 0 := by
    have h := congrFun he (⟨0,by omega⟩ : Fin (n+1))
    rw [jacobi_row] at h
    simpa only [if_pos rfl,if_true,zero_add,Pi.smul_apply,smul_eq_mul,← at_inside n u ⟨0,by omega⟩,z] using h
  have rows (k : ℕ) (hk : 1≤k) (hn : k≤n) :
      a k*z (k-1)+a (k+1)*z (k+1)=x*z k := by
    have h := congrFun he (⟨k,by omega⟩ : Fin (n+1))
    rw [jacobi_row] at h
    simpa only [if_neg (show k≠0 by omega),Pi.smul_apply,smul_eq_mul,
      ← at_inside n u ⟨k,by omega⟩,z] using h
  have recurrence (k : ℕ) (hk : k≤n) :
      P k*z k=poly L x k*z 0 ∧ P (k+1)*z (k+1)=poly L x (k+1)*z 0 := by
    induction k with
    | zero =>
      constructor
      · simp [P,poly]
      · simpa [P,poly] using row0
    | succ k ih =>
      have hh := ih (by omega)
      refine ⟨hh.2,?_⟩
      have hrow := rows (k+1) (by omega) hk
      have hrow' : a (k+2)*z (k+2)=x*z (k+1)-a (k+1)*z k := by
        rw [show k+1-1=k by omega] at hrow
        linarith
      calc
        P (k+1+1)*z (k+1+1) = P (k+1)*(a (k+2)*z (k+2)) := by rw [ps]; ring
        _ = x*(P (k+1)*z (k+1))-a (k+1)^2*(P k*z k) := by
          rw [hrow',ps k]
          ring
        _ = poly L x (k+1+1)*z 0 := by
          rw [hh.1,hh.2,pow_two,hL _ (by omega) hk]
          change _ = (x*poly L x (k+1)-L (k+1)*poly L x k)*z 0
          ring
  have h := (recurrence n le_rfl).2
  have hlast : z (n+1)=0 := at_outside n u _ (by omega)
  rw [hlast,mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (first_component_nonzero n a u x ha hu he)

def ratIncl : Inclusion ℚ ℝ where
  f := Rat.cast
  injective := Rat.cast_injective
  zero := by norm_num
  one := by norm_num
  add := by intro a b; norm_cast
  mul := by intro a b; norm_cast

def heronSq (a b c d : ℕ) (h : Admissible a b c d) (k : ℕ) : ℝ :=
  (physicalBond a b c d h k : ℝ)

def heronBond (a b c d : ℕ) (h : Admissible a b c d) (k : ℕ) :=
  Real.sqrt (heronSq a b c d h k)

theorem heronSq_pos (a b c d : ℕ) (h : Admissible a b c d) (k : ℕ)
    (hk : 1≤k) (hn : k≤width a b c d) : 0<heronSq a b c d h k := by
  let P := toCut a b c d h
  have hp := mul_pos ((increasing P k k hk le_rfl).1) ((gpos P k hk hn).1)
  unfold heronSq
  rw [show physicalBond a b c d h k=L P k from congrFun (raw_bond a b c d h) k]
  exact_mod_cast hp

def recoupledMatrix (a b c d : ℕ) (h : Admissible a b c d) :=
  jacobi (width a b c d) (heronBond a b c d h)

theorem recoupled_hermitian (a b c d : ℕ) (h : Admissible a b c d) :
    (recoupledMatrix a b c d h).IsHermitian := jacobi_hermitian _ _

/-- Actual finite Hermitian recoupling eigenvalue has the general unequal
four-spin gap. This is not a theorem assuming a root of a polynomial. -/
theorem recoupled_eigen_gap (a b c d : ℕ) (h : Admissible a b c d)
    (i : Fin (width a b c d+1))
    (hx : (recoupled_hermitian a b c d h).eigenvalues i ≠ 0) :
    ((half (hi a b c d)+1 : ℚ) : ℝ)^2 ≤ 16*((recoupled_hermitian a b c d h).eigenvalues i)^2 := by
  let H := recoupled_hermitian a b c d h
  let x := H.eigenvalues i
  let u : Fin (width a b c d+1) → ℝ := H.eigenvectorBasis i
  have hu : u≠0 := by
    intro hz
    apply H.eigenvectorBasis.orthonormal.ne_zero i
    exact (WithLp.toLp_injective 2) (by simpa [u] using hz)
  have he : recoupledMatrix a b c d h *ᵥu=x • u := H.mulVec_eigenvectorBasis i
  have hr := jacobi_root (width a b c d) (heronBond a b c d h) (heronSq a b c d h) u x
    (fun k hk hn => Real.sqrt_pos.mpr (heronSq_pos a b c d h k hk hn))
    (fun k hk hn => Real.mul_self_sqrt (heronSq_pos a b c d h k hk hn).le) hu he
  exact four_spin_gap a b c d h ratIncl (fun q hq => by
    change (0:ℝ)<(q:ℝ); exact_mod_cast hq) x hx hr

/-- Physical four-ray AL volume weight: x=4Q and V=ν √|Q|,
where ν is the original fixed orientation/physical normalization. -/
def heronVolumeWeight (ν : ℝ) (a b c d : ℕ) (h : Admissible a b c d)
    (i : Fin (width a b c d+1)) : ℝ :=
  ν*Real.sqrt (|(recoupled_hermitian a b c d h).eigenvalues i|/4)

theorem heronVolume_positive_gap (ν : ℝ) (hν : 0 < ν)
    (a b c d : ℕ) (h : Admissible a b c d) (i : Fin (width a b c d+1)) :
    heronVolumeWeight ν a b c d h i = 0 ∨ ν/4 ≤ heronVolumeWeight ν a b c d h i := by
  let x := (recoupled_hermitian a b c d h).eigenvalues i
  by_cases hx : x=0
  · left
    change ν*Real.sqrt (|x|/4)=0
    simp [hx]
  · right
    have hh := recoupled_eigen_gap a b c d h i hx
    have hA : (1:ℝ) ≤ ((half (hi a b c d)+1 : ℚ) : ℝ) := by
      have he : (1:ℚ) ≤ half (hi a b c d)+1 := by
        have hn := half_nonneg (hi a b c d)
        linarith
      exact_mod_cast he
    have hAsq : (1:ℝ)^2 ≤ ((half (hi a b c d)+1 : ℚ) : ℝ)^2 :=
      (sq_le_sq₀ (by norm_num) (by linarith)).2 hA
    have h1 : (1:ℝ) ≤ 16*x^2 := by exact le_trans (by norm_num at hAsq ⊢; exact hAsq) hh
    have h2 : (1/4:ℝ) ≤ |x| := by
      by_contra hh'
      have hl := lt_of_not_ge hh'
      have hs := (sq_lt_sq₀ (abs_nonneg x) (by norm_num : (0:ℝ)≤1/4)).2 hl
      rw [sq_abs] at hs
      nlinarith
    have h3 : (1/4:ℝ) ≤ Real.sqrt (|x|/4) := by
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by positivity)]
      linarith
    change ν/4 ≤ ν*Real.sqrt (|x|/4)
    calc
      _ = ν*(1/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hν.le

#print axioms heronVolume_positive_gap

#print axioms jacobi_row
#print axioms first_component_nonzero
#print axioms jacobi_root
#print axioms recoupled_eigen_gap
end LQG.Kinematics.HeronMatrixGap
